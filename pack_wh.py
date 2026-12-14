"""Print a standalone Lean proof of the Wilhelm–Heinrich theorem.

Run from the companion checkout with Python 3.12.

    python3 -I pack_wh.py > proofs/wilhelm-heinrich-oscillator-unique-limit-cycle.lean
    python3 -I tools/guard.py --timeout 1200 proofs/wilhelm-heinrich-oscillator-unique-limit-cycle.lean

This is a source formatter for the companion modules. The
unabridged source is available separately via combine_wh.py. The resulting
single file must still pass the unmodified project checker.
"""

from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
QUESTION = "wilhelm-heinrich-oscillator-unique-limit-cycle"
DIGEST = "4024e460116d28fc333f5e08195d27525ddfa0a95ce9907dba77538110cc5db3"
NAME = "Bio.wilhelm_heinrich_oscillator_unique_limit_cycle"

HEADER = """/-
# Uniqueness of the Wilhelm–Heinrich limit cycle

For all five positive rates with k₁ − k₄ > k₃ + k₅, exactly one nonconstant
positive periodic orbit exists, up to a common translation in time.
The proposed declaration is used only to specify the type of the final theorem.

This single-file submission abbreviates recurring names and drops intermediate
results that are unnecessary for the proof. Readable modules and the proof guide
are maintained on the wh-lean-reduction branch of bigdog69-lab/left-to-solve-biology.
The mathematical argument and references are in the note accompanying PR 432.
The proof below requires only the declared imports.
-/

"""

# Preserve the dependency order of the modules in the tested export.
MODULES = """
Widen Chord Reduction Maximum Coefficient Period Barrier Bridge Physical Family
Orientation AdjointFamily Continuation Cone Phase Arcs Universal SecondWeight
NewWeight ShiftedPeriod Basins ReturnMap SectionFlow Spectrum Compact Ordered
Rise HighGain PulseNorm Volterra Moments High Contract MomentData Before Tail
Decay Fast Mass Height PostMass Window InitialLow Minimum InitialCrest
InitialResponse Gap InitialMass Residual SmallInterval Depth CrestBound
BarrierAlgebra RisingBarrier RoundNine Extension MinorFlow FloquetPower Perron
Transition AdjointFlow Flow Antichain Transfer CompactWitness Secant Quadratic
SmoothFlow FullLine BuildFamily Exclusion Exterior PhysicalFlow NeutralRank
NeutralChart Persistence Omega Orbit Turning Poincare Unstable RoundTen
""".split()

# In the compiled modules, collect each declaration's references from its
# type and value (Lean.ConstantInfo.getUsedConstantsAsSet). Attach generated
# names to their enclosing declaration and start at Bio.<id>.proof.
# These were the only source declarations outside the transitive closure.
# Keeping this list explicit makes the export reproducible without local
# compiler artifacts. Recheck it whenever the source proof changes.
OMIT = set("""
Basins.Data
Basins.FlowData
Basins.FlowData.toData
Basins.FlowData.toReturnData
Basins.ReturnData
Basins.ReturnData.toData
Basins.SpectralData
Basins.SpectralData.toData
Basins.SpectralData.toFlowData
Basins.exists_cycle
Basins.failure
Basins.open_basin
Basins.positive_multiplier
Basins.project_exists
Basins.reduced
Bridge.NeutralOrbit
Bridge.OrbitCharts
Bridge.gain_charts
Bridge.inequalities
Bridge.project_of_orbit_charts
Coefficient.coeff_aux
Coefficient.coefficient
Coefficient.quartic
Coefficient.root_bounds
Coefficient.weight_positive
Continuation.AtNeutral
Continuation.AtUnstable
Continuation.Point
Continuation.Shot
Continuation.Shot.Curve
Continuation.Shot.D
Continuation.Shot.along
Continuation.Shot.curve
Continuation.Shot.first_kernel
Continuation.Triple
Continuation.neutral_curve
Continuation.unstable
GainCharts
HighGain.FastCycle.barrier
HighGain.FastCycle.time
HighGain.Shifted
HighGain.Volterra.apos
HighGain.fast_time
HighGain.full_traversal
HighGain.mass_deriv
HighGain.multiplier_bound
HighGain.outside_growth
NeutralCharts
NeutralCharts.higher
NewWeight.shifted_bracket
Period.estimate
Phase.neutral
Physical.Data.neutral
RoundNine.Inputs
RoundNine.Local
RoundNine.charts
RoundNine.project
RoundNine.strict
SecondWeight.high_bracket
Shooting.Augmented.dyn
Shooting.Augmented.local_dyn
Shooting.Data
Shooting.Evaluation
Shooting.Model
Shooting.Model.continuous_flow
Shooting.Model.data
Shooting.Model.evaluate
Shooting.compact
Shooting.compact_shots
Shooting.projection
Shooting.shots
Widen.Orbit.L
Widen.Orbit.S
Widen.Orbit.barrier
Widen.Orbit.peak_ratio
Widen.Orbit.periodic_max
Widen.Orbit.positive_S
Widen.Orbit.ratio_x
Widen.Orbit.z
cycle_iff_scalar
higher_gain_of_neutral
no_failing_gain
no_failure
project_iff_gap
project_of_gain_maximum
""".split())

DECLARATION = re.compile(
    r"^(?:(?:private|noncomputable) )?(?:def|abbrev|theorem|lemma|structure) ([^\s:({]+)"
)


def combine():
    statement = ROOT / "Statements" / (QUESTION + ".lean")
    if sha256(statement.read_bytes()).hexdigest() != DIGEST:
        raise SystemExit("Check the statement against PR 463 before generating this proof.")
    imports = set()
    output = ["noncomputable section", "namespace " + NAME]
    omitted = set()
    declarations = set()
    for module in MODULES:
        source = (ROOT / (module + ".lean")).read_text(encoding="utf-8")
        # The reviewed modules use flat block comments and no strings.
        source = re.sub(r"/-.*?-/", "", source, flags=re.S)
        source = re.sub(r"--(?! Source:)[^\n]*", "", source)
        if "/-" in source or "-/" in source:
            raise ValueError(f"Check nested comments in {module}")
        names, pending, lines = [], [], []
        drop = False
        used = False
        for raw in source.splitlines():
            line = raw.rstrip()
            if not line:
                continue
            if line.startswith("import "):
                if line.startswith(("import Mathlib.", "import Statements.")):
                    imports.add(line)
                elif line.split()[1] not in MODULES:
                    raise ValueError(f"Unexpected dependency in {module}: {line}")
                continue
            if line.startswith("#print axioms ") or line == "noncomputable section":
                continue
            if line.startswith(" "):
                if not drop:
                    lines.append(line)
                continue
            if line.startswith("namespace "):
                names.append(line.split()[1])
            elif line.startswith("end "):
                if names.pop() != line.split()[1]:
                    raise ValueError(f"Unbalanced namespace in {module}")
            elif line.startswith("-- Source:"):
                lines.append(line)
                continue
            elif line.endswith(" in"):
                pending.append(line)
                continue
            elif match := DECLARATION.match(line):
                key = ".".join(names + [match[1]]).removeprefix(NAME + ".")
                if key in declarations:
                    raise ValueError(f"Duplicate declaration {key}")
                declarations.add(key)
                drop = key in OMIT
                if drop:
                    omitted.add(key)
                else:
                    lines.extend(pending)
                    lines.append(line)
                    used = True
                pending.clear()
                continue
            elif not line.startswith("open "):
                raise ValueError(f"Unexpected command in {module}: {line}")
            if line not in ("namespace " + NAME, "end " + NAME):
                lines.append(line.replace(NAME + ".", "") if line.startswith(("namespace ", "end ")) else line)
        if names or pending:
            raise ValueError(f"Unexpected end of {module}")
        if used:
            output.extend(["section", *lines, "end"])
    if omitted != OMIT:
        raise ValueError(f"Check unused declarations {sorted(OMIT - omitted)}")
    output.extend(["end " + NAME, "end"])
    return "\n".join([*sorted(imports), *output]) + "\n"


def compact(s):
    """Reduce layout space, keeping the precedence and tactic nesting."""
    lines = []
    for raw in s.splitlines():
        if raw.startswith(("--", "import ")) or " renaming " in raw:
            lines.append(raw)
            continue
        text = raw.lstrip()
        indent = len(raw) - len(text)
        if not text:
            continue
        text = text.replace("theorem ", "lemma ")
        text = re.sub(r" *(:=|=>|→|∧|∨|↔|≤|≥|≠|∉|∈|⊆|=|:|,|×|•|\^|▸|↦|←|⊢|∘) *", r"\1", text)
        text = re.sub(r" *(<;>|<|>|\+|\*|/|-) *", r"\1", text)
        text = re.sub(
            r"(?<!\.)\b(rw|grind|linarith|simp|simpa|rwa|simp_all|simp_rw|field_simp|only|"
            r"nlinarith|norm_num|filter_upwards|obtain|gcongr|rw_mod_cast|simp_intro|simp_wf|"
            r"exact|refine|rcases|rintro|apply|intro|constructor) ([⟨\[])",
            r"\1\2", text,
        )
        text = re.sub(r"([⟨\[({]) +", r"\1", text)
        text = re.sub(r" +([⟩\])}])", r"\1", text)
        text = re.sub(
            r"(?<!\.)\b(by|exact|apply|refine|obtain|cases|change|intro|have|revert|induction|"
            r"use|show|from|using|using!|with|let) ([([{⟨])",
            r"\1\2", text,
        )
        text = re.sub(r"([}]) ([({\[])", r"\1\2", text)
        if text.startswith("· "):
            text = "·" + text[2:]
        # Keep adjacent symbols from forming a different token.
        text = text.replace("<-", "< -").replace("|*", "| *").replace("--", "- -")
        text = re.sub(r"(→|<)([rio])", r"\1 \2", text)
        lines.append(" " * ((indent + 1) // 2) + text)
    return "\n".join(lines) + "\n"


def tight(s):
    """Use compact Lean spellings for quantifiers and functions."""
    out = []
    for line in s.splitlines():
        if not line.startswith(("import ", "--", "open ")):
            line = line.replace("∀ ", "∀").replace("∃ ", "∃")
            line = re.sub(r"(?<![\w.])fun ", "λ ", line)
            line = re.sub(r"(λ [^=↦;]*?)=>", r"\1↦", line)
        out.append(line)
    return "\n".join(out) + "\n"


abbreviations = """
HasDerivAt HD
continuous_iff_continuousAt contIff
Continuous Cts
mul_le_mul_of_nonneg_left mulLeL
mul_le_mul_of_nonneg_right mulLeR
Function.Periodic Per
continuous_const cConst
hasDerivAt_id' dId
mul_pos mulP
mul_nonneg mulNN
sub_nonneg subNN
NormedAddCommGroup NACG
ContinuousAt CtAt
isCompact_Icc ccIcc
le_rfl leR
sub_pos subP
hasDerivAt_const dConst
monotoneOn_of_hasDerivWithinAt_nonneg monoOnD
pos_of_mul_pos_right posMulR
NormedSpace NSp
sq_nonneg sqNN
Real.exp_pos expP
sub_add_cancel subAdd
mul_div_cancel_left₀ mulDivL
continuousAt_const cAtC
mul_nonpos_of_nonpos_of_nonneg mulNP
le_div_iff₀ leDiv
strictMonoOn_of_deriv_pos strictOnD
zero_add zeroAdd
ContinuousOn CtOn
congrArg argEq
le_add_of_nonneg_right leAddR
mul_lt_mul_of_pos_left mulLtL
IsCompact Cpct
sub_zero subZ
intervalIntegrable_const intConst
smul_eq_mul smEq
sub_eq_zero subEq
mul_eq_zero mulEq
interior_subset intSub
continuous_snd cSnd
abs_nonneg absNN
div_le_div_of_nonneg_right divLeR
convex_Icc cvxIcc
continuous_fst cFst
continuous_id cId
ContDiffAt CDAt
mul_neg_of_pos_of_neg mulPN
Real.exp_nonneg expNN
div_lt_iff₀ divLt
add_pos_of_pos_of_nonneg addPN
Real.sum_le_exp_of_nonneg sumExp
mul_nonpos_of_nonneg_of_nonpos mulNP'
HasStrictFDerivAt HSFD
FiniteDimensional FinDim
le_max_right leMaxR
mul_lt_mul_of_pos_right mulLtR
monotone_of_hasDerivAt_nonneg monoD
self_mem_nhdsWithin selfNhd
mul_le_mul mulLe
pow_le_pow_left₀ powLeL
div_le_iff₀ divLe
Set.Ico_subset_Icc_self coInCc
isMinOn_iff minIff
zero_lt_one zeroLt
lt_mem_nhds ltNhd
nonneg_of_mul_nonneg_right nnMulR
div_mul_cancel₀ divMul
sq_pos_of_ne_zero sqPos
div_nonpos_of_nonpos_of_nonneg divNP
ODE_solution_unique_of_mem_Icc_right odeUnique
isClosed_le closedLe
intermediate_value_Icc ivtIcc
Set.Ioo_subset_Icc_self ooInCc
mul_div_cancel_right₀ mulDivR
div_pos divP
Real.exp_bound_div_one_sub_of_interval expBound
interior_Icc intIcc
eventually_eventually_nhds evEv
mem_nhdsWithin_of_mem_nhds subNhd
dist_zero_right distZ
mul_div_cancel₀ mulDiv
mul_comm mulC
Real.exp_one_lt_d9 eUpper
le_max_left leMaxL
Real.exp_add expAdd
add_nonneg addNN
mul_zero mulZ
antitoneOn_of_hasDerivWithinAt_nonpos antiOnD
le_antisymm leAnti
Set.right_mem_Icc rightIcc
add_right_comm addRC
Filter.eventually_ge_atTop evGE
Real.exp_le_exp expLe
Real.add_one_le_exp oneExp
continuousOn_id cOnId
mul_assoc mulA
mul_le_of_le_one_left mulLeOneL
isMaxOn_iff maxIff
DifferentiableAt DiffAt
add_zero addZ
StrictMonoOn SMOn
Set.mem_range_self inRng
lt_of_lt_of_le ltLe
min_le_right minLeR
IsLocalMax LMax
Set.mem_insert_of_mem inIns
sub_le_self subLe
Real.exp_nat_mul expNat
one_mul oneM
IsLocalMin LMin
zero_div zeroDiv
Set.left_mem_Icc leftIcc
lt_trichotomy ltTri
le_of_not_gt leNot
LocallyLipschitz LLip
map_smul mapSm
LocallyLipschitzOn LLipOn
Metric.mem_closedBall inCB
Filter.eventually_mem_set evMem
div_neg_of_neg_of_pos divNeg
pow_pos powP
sub_neg subN
continuousAt_id cAtId
add_le_add addLe
Real.exp_zero expZ
le_trans leT
mul_le_mul_iff_left₀ mulLeIffL
gt_mem_nhds gtNhd
HasFDerivAt HFD
lt_div_iff₀ ltDiv
mul_div_assoc mulDivA
ProperSpace PrSp
mul_le_mul_of_nonpos_left mulLeNL
intervalIntegral.integral_eq_sub_of_hasDerivAt intFTC
intervalIntegral.integral_add_adjacent_intervals intAdj
intervalIntegral.integral_const_mul intCMul
intervalIntegral.integral_mono_on intMono
intervalIntegral.integral_const intC
intervalIntegral.integral_sub intDiff
intervalIntegral.integral_hasDerivAt_right intDer
intervalIntegral.integral_add intSum
intervalIntegral.integral_nonneg intNN
intervalIntegral.integral_pos intPos
intervalIntegral.integral_neg intNeg
intervalIntegral.integral_zero intZ
intervalIntegral.integral_congr intCongr
intervalIntegral.integral_same intSame
intervalIntegral.integral_div intDiv
"""
short_local = """
State St
Variation VarT
HighGain HG
ScalarCycle SC
state st
Forward Fwd
FastCycle FC
Path Fn
Orbit Orb
Cycle Cy
Equations Eqs
ordered_L ordL
transition_zero tr0
Positive PosS
Sample Smpl
Shooting Sh
Section Sec
Surface Surf
Family Fam
Basins Bsn
tangent tanV
transition transM
transition_deriv trD
fundamental fund
PeriodicJet PJet
AdjointFamily AdjF
SpectralJet SJet
admissible adm
flow_exists flowEx
initialState initSt
aggregate agg
Invariant InvS
field_lipschitz fieldLip
FloquetPower FloqP
projected projV
ReturnChart RChart
intercept icept
ratio_hasDerivAt ratioD
Augmented Aug
MomentData MData
Geometry Geom
FailingGains FailG
minor_exists minorEx
RecoverY recY
RecoverZ recZ
Separation Sep
LinearTime LinT
transition_strong trPos
Exterior ExtS
ordered_z ordZ
PhysicalFlow PhFlow
StrictJet StJet
FullLine FL
AdjointFlow AdjFlow
ShootingFamily ShFam
Exclusion Excl
Orientation Orient
Coefficient Coeff
Transverse Trv
positive_U posU
has_chart hChart
minorOp_cont minorC
transfer_deriv transferD
tangent_solves tanSol
normalized_eigen normEig
continuous_at_time contTime
compensated compen
failing_gain failGain
weighted_growth wGrow
characteristic charEq
sector_boundary sectBd
strictly_increasing incr
local_turn locTurn
positive_root posRoot
lifted_quadratic liftedQ
residual_zero res0
ordered_barrier ordBar
normalized normed
FlowJet FJet
height_bound hBound
periodic_response perResp
PulseData PData
endstate endSt
secant_law secLaw
admissible_open admOpen
persistent persistF
bounded_state boundedSt
linearized_factor linFact
extended_return extRet
power_nonnegative powNN
finite_time finTime
section_limit secLim
section_positive secPos
exponential expo
transfer_strong trStrong
general_solution genSol
identified identif
positive_filter posFilt
carrier_invariant carrInv
initial_response initResp
global_existence globEx
diagonalize diag2
flow_solves flowSol
logarithmic logVar
uniform_period uniPer
monodromy monoM
trajectory traj
"""


def local_names(s):
    """Shorten selected names of declarations in this proof consistently."""
    words = set(re.findall(r"[\w'!?]+", s))
    pairs = (t.split() for t in short_local.splitlines() if t.strip())
    names = {k: v for k, v in pairs if k in words and v not in words}
    refs = re.compile(r"(?<![\w'!?])(?:" + "|".join(names) + r")(?![\w'!?])")
    return "\n".join(
        line if line.startswith(("import ", "--")) else refs.sub(lambda m: names[m[0]], line)
        for line in s.splitlines()
    ) + "\n"


def transform(s):
    """Use explicit open-renaming declarations for repeated external references."""
    groups = defaultdict(list)
    mapping = {}
    tokens = set(re.findall(r"[\w'!?]+", s))
    for full, short in (line.split() for line in abbreviations.splitlines() if line.strip()):
        if short in tokens:
            print("Skipping existing abbreviation", short, file=sys.stderr)
            continue
        ns, _, key = full.rpartition(".")
        mapping[full] = short
        if ns != "intervalIntegral":
            mapping[key] = short
        groups[ns or "_root_"].append(key + "→ " + short)

    def shorten(m):
        if m[0][0].isupper() and "." not in m[0] and m.string[m.end():].startswith("."):
            return m[0]
        return mapping[m[0]]

    choices = "|".join(map(re.escape, sorted(mapping, key=len, reverse=True)))
    refs = re.compile(r"(?<![\w'!?.])(?:" + choices + r")(?![\w'!?])")
    out = []
    for line in s.splitlines():
        if not line.startswith(("open ", "--", "import ", "namespace ", "end ")):
            line = refs.sub(shorten, line)
        out.append(line)
        if line == "namespace " + NAME:
            for ns, items in groups.items():
                for i in range(0, len(items), 5):
                    out.append("open " + ns + " renaming " + ",".join(items[i:i+5]))
    return local_names("\n".join(out) + "\n")


if __name__ == "__main__":
    text = HEADER + transform(tight(compact(combine())))
    if len(text) > 500_000:
        raise SystemExit("File exceeds the project Lean source limit.")
    print(text, end="")
