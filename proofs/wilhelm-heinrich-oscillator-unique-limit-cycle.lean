/-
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

import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Ultrafilter
import Statements.«wilhelm-heinrich-oscillator-unique-limit-cycle»
noncomputable section
namespace Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
open _root_ renaming HasDerivAt→ HD,continuous_iff_continuousAt→ contIff,Continuous→ Cts,mul_le_mul_of_nonneg_left→ mulLeL,mul_le_mul_of_nonneg_right→ mulLeR
open _root_ renaming continuous_const→ cConst,hasDerivAt_id'→ dId,mul_pos→ mulP,mul_nonneg→ mulNN,sub_nonneg→ subNN
open _root_ renaming NormedAddCommGroup→ NACG,ContinuousAt→ CtAt,isCompact_Icc→ ccIcc,le_rfl→ leR,sub_pos→ subP
open _root_ renaming hasDerivAt_const→ dConst,monotoneOn_of_hasDerivWithinAt_nonneg→ monoOnD,pos_of_mul_pos_right→ posMulR,NormedSpace→ NSp,sq_nonneg→ sqNN
open _root_ renaming sub_add_cancel→ subAdd,mul_div_cancel_left₀→ mulDivL,continuousAt_const→ cAtC,mul_nonpos_of_nonpos_of_nonneg→ mulNP,le_div_iff₀→ leDiv
open _root_ renaming strictMonoOn_of_deriv_pos→ strictOnD,zero_add→ zeroAdd,ContinuousOn→ CtOn,congrArg→ argEq,le_add_of_nonneg_right→ leAddR
open _root_ renaming mul_lt_mul_of_pos_left→ mulLtL,IsCompact→ Cpct,sub_zero→ subZ,intervalIntegrable_const→ intConst,smul_eq_mul→ smEq
open _root_ renaming sub_eq_zero→ subEq,mul_eq_zero→ mulEq,interior_subset→ intSub,continuous_snd→ cSnd,abs_nonneg→ absNN
open _root_ renaming div_le_div_of_nonneg_right→ divLeR,convex_Icc→ cvxIcc,continuous_fst→ cFst,continuous_id→ cId,ContDiffAt→ CDAt
open _root_ renaming mul_neg_of_pos_of_neg→ mulPN,div_lt_iff₀→ divLt,add_pos_of_pos_of_nonneg→ addPN,mul_nonpos_of_nonneg_of_nonpos→ mulNP',HasStrictFDerivAt→ HSFD
open _root_ renaming FiniteDimensional→ FinDim,le_max_right→ leMaxR,mul_lt_mul_of_pos_right→ mulLtR,monotone_of_hasDerivAt_nonneg→ monoD,self_mem_nhdsWithin→ selfNhd
open _root_ renaming mul_le_mul→ mulLe,pow_le_pow_left₀→ powLeL,div_le_iff₀→ divLe,isMinOn_iff→ minIff,zero_lt_one→ zeroLt
open _root_ renaming lt_mem_nhds→ ltNhd,nonneg_of_mul_nonneg_right→ nnMulR,div_mul_cancel₀→ divMul,sq_pos_of_ne_zero→ sqPos,div_nonpos_of_nonpos_of_nonneg→ divNP
open _root_ renaming ODE_solution_unique_of_mem_Icc_right→ odeUnique,isClosed_le→ closedLe,intermediate_value_Icc→ ivtIcc,mul_div_cancel_right₀→ mulDivR,div_pos→ divP
open _root_ renaming interior_Icc→ intIcc,eventually_eventually_nhds→ evEv,mem_nhdsWithin_of_mem_nhds→ subNhd,dist_zero_right→ distZ,mul_div_cancel₀→ mulDiv
open _root_ renaming mul_comm→ mulC,le_max_left→ leMaxL,add_nonneg→ addNN,mul_zero→ mulZ,antitoneOn_of_hasDerivWithinAt_nonpos→ antiOnD
open _root_ renaming le_antisymm→ leAnti,add_right_comm→ addRC,continuousOn_id→ cOnId,mul_assoc→ mulA,mul_le_of_le_one_left→ mulLeOneL
open _root_ renaming isMaxOn_iff→ maxIff,DifferentiableAt→ DiffAt,add_zero→ addZ,StrictMonoOn→ SMOn,lt_of_lt_of_le→ ltLe
open _root_ renaming min_le_right→ minLeR,IsLocalMax→ LMax,sub_le_self→ subLe,one_mul→ oneM,IsLocalMin→ LMin
open _root_ renaming zero_div→ zeroDiv,lt_trichotomy→ ltTri,le_of_not_gt→ leNot,LocallyLipschitz→ LLip,map_smul→ mapSm
open _root_ renaming LocallyLipschitzOn→ LLipOn,div_neg_of_neg_of_pos→ divNeg,pow_pos→ powP,sub_neg→ subN,continuousAt_id→ cAtId
open _root_ renaming add_le_add→ addLe,le_trans→ leT,mul_le_mul_iff_left₀→ mulLeIffL,gt_mem_nhds→ gtNhd,HasFDerivAt→ HFD
open _root_ renaming lt_div_iff₀→ ltDiv,mul_div_assoc→ mulDivA,ProperSpace→ PrSp,mul_le_mul_of_nonpos_left→ mulLeNL
open Function renaming Periodic→ Per
open Real renaming exp_pos→ expP,exp_nonneg→ expNN,sum_le_exp_of_nonneg→ sumExp,exp_bound_div_one_sub_of_interval→ expBound,exp_one_lt_d9→ eUpper
open Real renaming exp_add→ expAdd,exp_le_exp→ expLe,add_one_le_exp→ oneExp,exp_nat_mul→ expNat,exp_zero→ expZ
open Set renaming Ico_subset_Icc_self→ coInCc,Ioo_subset_Icc_self→ ooInCc,right_mem_Icc→ rightIcc,mem_range_self→ inRng,mem_insert_of_mem→ inIns
open Set renaming left_mem_Icc→ leftIcc
open Filter renaming eventually_ge_atTop→ evGE,eventually_mem_set→ evMem
open Metric renaming mem_closedBall→ inCB
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt→ intFTC,integral_add_adjacent_intervals→ intAdj,integral_const_mul→ intCMul,integral_mono_on→ intMono,integral_const→ intC
open intervalIntegral renaming integral_sub→ intDiff,integral_hasDerivAt_right→ intDer,integral_add→ intSum,integral_nonneg→ intNN,integral_pos→ intPos
open intervalIntegral renaming integral_neg→ intNeg,integral_zero→ intZ,integral_congr→ intCongr,integral_same→ intSame,integral_div→ intDiv
section
namespace Widen
open Function
lemma filter_pos {T:ℝ}{f g:ℝ→ℝ}(hT:0<T) (hper:Per f T)
  (hd:∀t,HD f (g t-f t) t) (hgn:∀t,0≤g t)
  (hgp:∃u,0<g u):∀t,0<f t:=by
 have hinc:Monotone (λ t↦Real.exp t*f t):=by
  apply monoD (f':=λ t↦Real.exp t*g t)
  ·intro t
   apply((Real.hasDerivAt_exp t).mul (hd t)).congr_deriv
   ring
  ·exact λ t↦mulNN (expP t).le (hgn t)
 have hn (t:ℝ):0≤f t:=by
  have cmp:=hinc (show t≤t+T by linarith)
  simp only[hper t] at cmp
  have e:Real.exp t<Real.exp (t+T):=Real.exp_lt_exp.mpr (by linarith)
  by_contra! bad
  exact(mul_lt_mul_of_neg_right e bad).not_ge cmp
 obtain⟨u,hu⟩:=hgp
 have hp:0<f u:=by
  by_contra! bad
  have hm:LMin f u:=Filter.Eventually.of_forall λ x↦bad.trans (hn x)
  linarith only[hm.hasDerivAt_eq_zero (hd u),hu,bad]
 intro t
 obtain⟨n,hn⟩:=exists_nat_gt ((u-t)/T)
 have ht:u≤t+n*T:=by linarith only[(divLt hT).mp hn]
 have cmp:=hinc ht
 simp only[hper.nat_mul n t] at cmp
 exact(mul_pos_iff_of_pos_left (expP _)).mp ((mulP (expP u) hp).trans_le cmp)
structure Orb where
 T:ℝ
 p:ℝ
 x:ℝ→ℝ
 v:ℝ→ℝ
 a:ℝ→ℝ
 q:ℝ→ℝ
 U:ℝ→ℝ
 W:ℝ→ℝ
 posT:0<T
 posx:∀t,0<x t
 posW:∀t,0<W t
 perx:Per x T
 perv:Per v T
 pera:Per a T
 perq:Per q T
 perU:Per U T
 perW:Per W T
 trough:∃t,v t=0
 moves:∃t,v t≠0
 hx:∀t,HD x (x t*v t) t
 hv:∀t,HD v (a t) t
 ha:∀t,HD a (q t*a t-U t*v t) t
 hq:∀t,HD q (U t-p-q t-q t^2) t
 hU:∀t,HD U (x t-(1+q t)*U t) t
 hW:∀t,HD W (q t*W t) t
namespace Orb
def dq (o:Orb) (t:ℝ):=o.U t-o.p-o.q t-o.q t^2
def dU (o:Orb) (t:ℝ):=o.x t-(1+o.q t)*o.U t
def ddq (o:Orb) (t:ℝ):=o.dU t-(1+2*o.q t)*o.dq t
def ddU (o:Orb) (t:ℝ):=o.x t*o.v t-(1+o.q t)*o.dU t-o.U t*o.dq t
def E (o:Orb) (t:ℝ):=o.dU t*o.v t-o.dq t*o.a t
lemma hdq (o:Orb) (t:ℝ):HD o.dq (o.ddq t) t:=by
 apply((((o.hU t).sub_const o.p).sub (o.hq t)).sub ((o.hq t).pow 2)).congr_deriv
 simp only[ddq,dq,dU]
 ring
lemma hdU (o:Orb) (t:ℝ):HD o.dU (o.ddU t) t:=by
 apply((o.hx t).sub (((o.hq t).const_add 1).mul (o.hU t))).congr_deriv
 simp only[ddU,dq,dU]
 ring
lemma hE (o:Orb) (t:ℝ):
  HD o.E (o.x t*o.v t^2-(1+o.q t)*o.E t) t:=by
 apply(((o.hdU t).mul (o.hv t)).sub ((o.hdq t).mul (o.ha t))).congr_deriv
 simp only[E,ddq,ddU]
 ring
lemma perE (o:Orb):Per o.E o.T:=by
 intro t
 simp only[E,dq,dU,o.perx t,o.perv t,o.pera t,o.perq t,o.perU t]
lemma posE (o:Orb) (t:ℝ):0< o.E t:=by
 let f:=λ t↦o.E t*o.W t
 let g:=λ t↦o.x t*o.v t^2*o.W t
 have hf:∀u,HD f (g u-f u) u:=by
  intro u
  apply((o.hE u).mul (o.hW u)).congr_deriv
  simp only[g,f]
  ring
 have hg:∀u,0≤g u:=
  λ u↦mulNN (mulNN (o.posx u).le (sqNN _)) (o.posW u).le
 obtain⟨u,hu⟩:=o.moves
 have gp:0<g u:=mulP (mulP (o.posx u) (sqPos hu)) (o.posW u)
 have pf:Per f o.T:=by
  intro u
  simp only[f,o.perE u,o.perW u]
 exact(mul_pos_iff_of_pos_right (o.posW t)).mp (filter_pos o.posT pf hf hg ⟨u,gp⟩ t)
lemma critical (o:Orb) {t:ℝ}(h:o.dq t=0):0< o.ddq t*o.v t:=by
 simpa only[ddq,E,h,mulZ,zero_mul,subZ] using o.posE t
lemma moving_slope (o:Orb):∃t,o.dq t≠0:=by
 obtain⟨t,ht⟩:=o.trough
 refine⟨t,?_⟩
 intro hz
 have h:=o.critical hz
 rw[ht,mulZ] at h
 exact(lt_irrefl _ h)
end Orb
structure VarT (o:Orb) where
 yI:ℝ→ℝ
 vI:ℝ→ℝ
 aI:ℝ→ℝ
 qI:ℝ→ℝ
 UI:ℝ→ℝ
 rate:ℝ→ℝ
 perqI:Per qI o.T
 perUI:Per UI o.T
 orient:∀t,o.v t*vI t-o.a t*yI t=o.W t
 fact:∀t,aI t=o.q t*vI t-o.U t*yI t
 hqI:∀t,HD qI
  (UI t-(1+2*o.q t)*qI t+rate t*o.dq t) t
 hUI:∀t,HD UI
  (o.x t*yI t-(1+o.q t)*UI t-o.U t*qI t+rate t*o.dU t) t
 orig:∀t,HD aI
  (-aI t-o.p*vI t-o.x t*yI t+rate t*(o.q t*o.a t-o.U t*o.v t)) t
 prod:∀t,HD aI
  (o.q t*aI t-o.U t*vI t+o.a t*qI t-o.v t*UI t+
   rate t*(o.q t*o.a t-o.U t*o.v t)) t
namespace VarT
def D {o:Orb}(z:VarT o) (t:ℝ):=o.dq t*z.UI t-o.dU t*z.qI t
def R {o:Orb}(z:VarT o) (t:ℝ):=o.dq t*z.yI t-o.v t*z.qI t
def F {o:Orb}(z:VarT o) (t:ℝ):=z.D t*o.W t^2/o.E t
def forcing (o:Orb) (t:ℝ):=o.x t*o.dq t^2*o.W t^3/o.E t^2
lemma lin {o:Orb}(z:VarT o) (t:ℝ):
  o.v t*z.UI t-o.a t*z.qI t+o.dq t*z.vI t-o.dU t*z.yI t=0:=by
 have h:=(z.orig t).unique (z.prod t)
 rw[z.fact t] at h
 unfold Orb.dq Orb.dU
 linear_combination h
lemma cofactor {o:Orb}(z:VarT o) (t:ℝ):
  o.E t*z.R t=o.dq t^2*o.W t+o.v t^2*z.D t:=by
 unfold Orb.E R D
 rw[←z.orient t]
 linear_combination-(o.v t*o.dq t)*z.lin t
lemma hD {o:Orb}(z:VarT o) (t:ℝ):
  HD z.D (o.x t*z.R t-(2+3*o.q t)*z.D t) t:=by
 apply(((o.hdq t).mul (z.hUI t)).sub ((o.hdU t).mul (z.hqI t))).congr_deriv
 simp only[Orb.ddq,Orb.ddU,D,R]
 ring
lemma hF {o:Orb}(z:VarT o) (t:ℝ):
  HD z.F (forcing o t-z.F t) t:=by
 have he:=o.posE t
 apply(((z.hD t).mul ((o.hW t).pow 2)).div (o.hE t) he.ne').congr_deriv
 simp only[forcing,F,Pi.mul_apply,Pi.pow_apply]
 field_simp
 linear_combination (o.x t*o.W t^2)*z.cofactor t
lemma perF {o:Orb}(z:VarT o):Per z.F o.T:=by
 intro t
 simp only[F,D,Orb.dq,Orb.dU,o.perE t,o.perW t,o.perx t,o.perq t,
  o.perU t,z.perqI t,z.perUI t]
lemma posD {o:Orb}(z:VarT o) (t:ℝ):0<z.D t:=by
 have hn (u:ℝ):0≤forcing o u:=by
  unfold forcing
  have hx:=o.posx u
  have hw:=o.posW u
  positivity
 obtain⟨u,hq⟩:=o.moving_slope
 have hp:0<forcing o u:=by
  unfold forcing
  have hx:=o.posx u
  have hw:=o.posW u
  have he:=o.posE u
  positivity
 have hf:=filter_pos o.posT z.perF z.hF hn ⟨u,hp⟩ t
 exact(mul_pos_iff_of_pos_right (powP (o.posW t) 2)).mp
  ((div_pos_iff_of_pos_right (o.posE t)).mp hf)
lemma widening {o:Orb}(z:VarT o) (t:ℝ):
  0< o.dq t*(z.UI t-(1+2*o.q t)*z.qI t)-o.ddq t*z.qI t:=by
 have h:=z.posD t
 unfold D at h
 unfold Orb.ddq
 linarith only[h]
end VarT
end Widen
end
section
namespace Chord
open Set Filter Topology MeasureTheory
private lemma ratio_at_turn {f u:ℝ→ℝ}{x a:ℝ}(hf:HD f 0 x)
  (hu:HD u a x) (ha:a≠0) (fz:f x=0) (uz:u x=0):
  CtAt (λ t↦f t/u t) x:=by
 rw[continuousAt_iff_punctured_nhds]
 simp only[fz,uz,zeroDiv]
 have hh:=hf.tendsto_slope.div hu.tendsto_slope ha
 rw[zeroDiv] at hh
 refine hh.congr' ?_
 filter_upwards[selfNhd] with t ht
 have hn:t-x≠0:=sub_ne_zero.mpr ht
 change slope f x t/slope u x t=f t/u t
 simp only[slope_def_field,fz,uz,subZ]
 exact div_div_div_cancel_right₀ hn _ _
lemma arc {f g u a Q V e:ℝ→ℝ}{l r:ℝ}
  (hlr:l< r)
  (df:∀t,HD f (g t*u t) t)
  (du:∀t,HD u (a t) t)
  (dQ:∀t,HD Q (V t+e t*u t) t)
  (cg:Cts g) (ce:Cts e)
  (turn:∀t,u t=0→f t=0∧a t≠0)
  (ends:u l=0∧u r=0)
  (regular:∀t∈Ioo l r,u t≠0∧0<f t)
  (wide:∀t,0<u t*V t-a t*Q t):
  (∫ t in l..r,g t*Q t+f t*e t)<0:=by
 let j:=λ t↦g t*Q t+f t*e t
 let H:=λ t↦∫ x in l..t,j x
 let K:=λ t↦H t-f t/u t*Q t
 have cf:Cts f:=contIff.mpr λ t↦(df t).continuousAt
 have cQ:Cts Q:=contIff.mpr λ t↦(dQ t).continuousAt
 have cj:Cts j:=(cg.mul cQ).add (cf.mul ce)
 have dH (t:ℝ):HD H (j t) t:=
  intDer (cj.intervalIntegrable l t)
   cj.aestronglyMeasurable.stronglyMeasurableAtFilter cj.continuousAt
 have cc:Cts K:=by
  apply contIff.mpr
  intro t
  apply(dH t).continuousAt.sub
  refine ContinuousAt.mul ?_ (dQ t).continuousAt
  by_cases h:u t=0
  ·obtain⟨hz,ha⟩:=turn t h
   exact ratio_at_turn (by simpa only[h,mulZ] using df t) (du t) ha hz h
  exact(df t).continuousAt.div (du t).continuousAt h
 have anti:StrictAntiOn K (Icc l r):=by
  apply strictAntiOn_of_deriv_neg (cvxIcc l r) cc.continuousOn
  rw[intIcc]
  intro t ht
  obtain⟨hu,hf⟩:=regular t ht
  have hd:HD K (-(f t*(u t*V t-a t*Q t)/u t^2)) t:=by
   apply((dH t).sub (((df t).div (du t) hu).mul (dQ t))).congr_deriv
   dsimp [j]
   field_simp
   ring
  rw[hd.deriv]
  exact neg_lt_zero.mpr (divP (mulP hf (wide t)) (sqPos hu))
 have hm:=anti (leftIcc.mpr hlr.le) (rightIcc.mpr hlr.le) hlr
 simpa[K,H,j,ends.1,ends.2] using hm
def P (p x:ℝ):ℝ:=(1+x)*(x^2+x+p)
def P' (p x:ℝ):ℝ:=3*x^2+4*x+1+p
def slopeP (p l r:ℝ):ℝ:=1+p+2*(l+r)+l^2+l*r+r^2
def icept (p l r:ℝ):ℝ:=p-l*r*(2+l+r)
def gap (p l r x:ℝ):ℝ:=icept p l r+slopeP p l r*x-P p x
lemma gap_eq (p l r x:ℝ):
  gap p l r x=(x-l)*(r-x)*(2+l+r+x):=by
 unfold gap icept slopeP P
 ring
lemma slope_pos {p l r:ℝ}(hp:0<p) (hl:-(1/2:ℝ)<l) (hr:0< r):
  0<slopeP p l r:=by
 unfold slopeP
 nlinarith[sqNN l,sqNN r,mulP (show 0<l+1/2 by linarith) hr]
private lemma gap_deriv {q:ℝ→ℝ}{p l r x v:ℝ}
  (h:HD q v x):
  HD (λ t↦gap p l r (q t)) ((slopeP p l r-P' p (q x))*v) x:=by
 apply(((h.const_mul (slopeP p l r)).const_add (icept p l r)).sub
  ((h.const_add 1).mul (((h.pow 2).add h).add_const p))).congr_deriv
 simp only[P',Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
 ring
lemma chord_inequality {p m l r z T tI rI:ℝ}{q u a Q V e:ℝ→ℝ}
  (hp:0<p) (hl:-(1/2:ℝ)<l) (hr:0< r)
  (hz:0<z) (ht:z<T)
  (dq:∀t,HD q (u t) t)
  (du:∀t,HD u (a t) t)
  (dQ:∀t,HD Q (V t+e t*u t) t)
  (ce:Cts e)
  (turn:∀t,u t=0→(q t=l∨q t=r)∧a t≠0)
  (ends:u 0=0∧u z=0∧u T=0)
  (levels:∀t∈Icc 0 T,l≤q t∧q t≤r)
  (reg:∀t∈Ioo 0 T,t≠z→u t≠0∧l<q t∧q t< r)
  (wide:∀t,0<u t*V t-a t*Q t)
  (qmean:(∫ t in (0:ℝ)..T,q t)=0)
  (pmean:(∫ t in (0:ℝ)..T,P p (q t))=p*m*T)
  (tvar:(∫ t in (0:ℝ)..T,e t)=tI)
  (qvar:(∫ t in (0:ℝ)..T,(Q t+q t*e t))=rI)
  (pvar:(∫ t in (0:ℝ)..T,(P' p (q t)*Q t+P p (q t)*e t))=p*m*tI):
  0< icept p l r-p*m∧0<slopeP p l r∧
   (icept p l r-p*m)*tI+slopeP p l r*rI<0:=by
 let A:=icept p l r
 let B:=slopeP p l r
 let f:=λ t↦gap p l r (q t)
 let g:=λ t↦B-P' p (q t)
 have hT:=hz.trans ht
 have cq:Cts q:=contIff.mpr λ t↦(dq t).continuousAt
 have cQ:Cts Q:=contIff.mpr λ t↦(dQ t).continuousAt
 have cf:Cts f:=by unfold f gap P; fun_prop
 have cg:Cts g:=by unfold g P'; fun_prop
 have cp:Cts (λ t↦P p (q t)):=by unfold P; fun_prop
 have df:∀t,HD f (g t*u t) t:=λ t↦gap_deriv (dq t)
 have tr (t:ℝ) (eq:u t=0):f t=0∧a t≠0:=by
  obtain⟨ho,ha⟩:=turn t eq
  refine⟨?_,ha⟩
  unfold f
  rw[gap_eq]
  rcases ho with h | h<;>simp[h]
 have hreg (t:ℝ) (ht':t∈Ioo 0 T) (hn:t≠z):u t≠0∧0<f t:=by
  obtain⟨hu,h₁,h₂⟩:=reg t ht' hn
  refine⟨hu,?_⟩
  unfold f
  rw[gap_eq]
  exact mulP (mulP (subP.mpr h₁) (subP.mpr h₂)) (by linarith only[hl,hr,h₁])
 have hpos:0<∫ t in (0:ℝ)..T,f t:=by
  apply intPos hT cf.continuousOn
  ·intro t ht'
   obtain⟨h₁,h₂⟩:=levels t ⟨ht'.1.le,ht'.2⟩
   unfold f
   rw[gap_eq]
   exact mulNN (mulNN (subNN.mpr h₁) (subNN.mpr h₂))
    (by linarith only[hl,hr,h₁])
  obtain⟨y,hy,hy'⟩:=exists_between hz
  exact⟨y,⟨hy.le,(hy'.trans ht).le⟩,(hreg y ⟨hy,hy'.trans ht⟩ hy'.ne).2⟩
 have hf:(∫ t in (0:ℝ)..T,f t)=(A-p*m)*T:=by
  change(∫ t in (0:ℝ)..T,(A+B*q t-P p (q t)))=_
  have cB:Cts (λ t↦B*q t):=cConst.mul cq
  have cA:Cts (λ t↦A+B*q t):=cConst.add cB
  rw[intDiff (cA.intervalIntegrable 0 T)
   (cp.intervalIntegrable 0 T),intSum
   (intConst) (cB.intervalIntegrable 0 T),
   intC,intCMul,qmean,pmean,smEq]
  ring
 rw[hf] at hpos
 refine⟨pos_of_mul_pos_left hpos hT.le,slope_pos hp hl hr,?_⟩
 have h₁:=arc hz df du dQ cg ce tr ⟨ends.1,ends.2.1⟩
  (λ t h↦hreg t ⟨h.1,h.2.trans ht⟩ h.2.ne) wide
 have h₂:=arc ht df du dQ cg ce tr ⟨ends.2.1,ends.2.2⟩
  (λ t h↦hreg t ⟨hz.trans h.1,h.2⟩ h.1.ne') wide
 have cj:Cts (λ t↦g t*Q t+f t*e t):=(cg.mul cQ).add (cf.mul ce)
 have hneg:=add_neg h₁ h₂
 rw[intAdj (cj.intervalIntegrable 0 z)
   (cj.intervalIntegrable z T)] at hneg
 have rewriteJ:(λ t↦g t*Q t+f t*e t)=
   (λ t↦A*e t+B*(Q t+q t*e t)-(P' p (q t)*Q t+P p (q t)*e t)):=by
  funext t
  dsimp [g,f,gap,A,B]
  ring
 have c₁:Cts (λ t↦A*e t):=cConst.mul ce
 have c₂:Cts (λ t↦B*(Q t+q t*e t)):=cConst.mul (cQ.add (cq.mul ce))
 have c₀:Cts (λ t↦A*e t+B*(Q t+q t*e t)):=c₁.add c₂
 have c₃:Cts (λ t↦P' p (q t)*Q t+P p (q t)*e t):=by
  unfold P P'
  fun_prop
 rw[rewriteJ,intDiff (c₀.intervalIntegrable 0 T)
    (c₃.intervalIntegrable 0 T),intSum (c₁.intervalIntegrable 0 T)
    (c₂.intervalIntegrable 0 T),intCMul,
    intCMul,tvar,qvar,pvar] at hneg
 change(A-p*m)*tI+B*rI<0
 linarith only[hneg]
end Chord
end
section
abbrev Fn:=ℝ→ℝ
def SC (k p b d q:ℝ) (x v a:Fn):Prop:=
 (∀t,0<x t∧v t<k∧a t<b*(k-v t))∧
 (∀t,HD x (v t*x t) t∧HD v (a t) t∧
  HD a (b*q*(k-v t)-(b+q)*a t-p*d*q*x t) t)∧
 (∃T,0<T∧∀t,x (t+T)=x t∧v (t+T)=v t∧a (t+T)=a t)∧
 (∃s t,x s≠x t∨v s≠v t∨a s≠a t)
def First (k p:ℝ) (y:Fn):Fn:=λ t↦k-p*y t
def Second (k p b q:ℝ) (y z:Fn):Fn:=
 λ t↦b*(k-First k p y t)-p*q*z t
noncomputable def recY (k p:ℝ) (v:Fn):Fn:=λ t↦(k-v t)/p
noncomputable def recZ (k p b q:ℝ) (v a:Fn):Fn:=
 λ t↦(b*(k-v t)-a t)/(p*q)
private lemma undo {p q:ℝ}(k b:ℝ) (hp:0<p) (hq:0<q) (y z:Fn):
  recY k p (First k p y)=y∧
  recZ k p b q (First k p y) (Second k p b q y z)=z:=by
 constructor<;>funext t<;>simp only[First,Second,recY,recZ]<;>field_simp<;>ring
private lemma redo {p q:ℝ}(k b:ℝ) (hp:0<p) (hq:0<q) (v a:Fn):
  First k p (recY k p v)=v∧
  Second k p b q (recY k p v) (recZ k p b q v a)=a:=by
 constructor<;>funext t<;>simp only[First,Second,recY,recZ]<;>
  field_simp<;>ring
lemma toScalar {h p b d q:ℝ}{x y z:Fn}(hp:0<p) (hq:0<q) (hc:IsCycle h p b d q x y z):
  SC (h-d) p b d q x (First (h-d) p y) (Second (h-d) p b q y z):=by
 obtain⟨pos,derivs,⟨T,hT,per⟩,⟨s,t,ne⟩⟩:=hc
 refine⟨?_,?_,⟨T,hT,?_⟩,⟨s,t,?_⟩⟩
 ·intro i
  obtain⟨hx,hy,hz⟩:=pos i
  exact⟨hx,sub_lt_self _ (mulP hp hy),sub_lt_self _ (mulP (mulP hp hq) hz)⟩
 ·intro i
  obtain⟨hx,hy,hz⟩:=derivs i
  have hv:=(hy.const_mul p).const_sub (h-d)
  have ha:=((hv.const_sub (h-d)).const_mul b).sub (hz.const_mul (p*q))
  refine⟨?_,?_,?_⟩
  ·rw[show First (h-d) p y i*x i=(h-d)*x i-p*x i*y i by unfold First; ring]
   exact hx
  ·rw[show Second (h-d) p b q y z i=-(p*(q*z i-b*y i)) by unfold Second First; ring]
   exact hv
  ·rw[show b*q*(h-d-First (h-d) p y i)-(b+q)*Second (h-d) p b q y z i-
       p*d*q*x i=b*- -(p*(q*z i-b*y i))-p*q*(d*x i-q*z i) by
      unfold Second First; ring]
   exact ha
 ·intro i
  obtain⟨hx,hy,hz⟩:=per i
  simp only[Second,First,hx,hy,hz,and_self]
 ·by_contra hn
  have nx:=(not_or.mp hn).1
  have na:=(not_or.mp (not_or.mp hn).2).2
  have hv:=not_not.mp (not_or.mp (not_or.mp hn).2).1
  have ha:=not_not.mp na
  obtain⟨ey,ez⟩:=undo (h-d) b hp hq y z
  have hy:y s=y t:=by rw[←ey]; unfold recY; rw[hv]
  have hz:z s=z t:=by rw[←ez]; unfold recZ; rw[hv,ha]
  exact ne.elim nx (λ e↦e.elim (λ g↦g hy) (λ g↦g hz))
lemma fromScalar {h p b d q:ℝ}{x v a:Fn}(hp:0<p) (hq:0<q) (hc:SC (h-d) p b d q x v a):
  IsCycle h p b d q x (recY (h-d) p v) (recZ (h-d) p b q v a):=by
 obtain⟨pos,derivs,⟨T,hT,per⟩,⟨s,t,ne⟩⟩:=hc
 refine⟨?_,?_,⟨T,hT,?_⟩,⟨s,t,?_⟩⟩
 ·intro i
  obtain⟨hx,hv,ha⟩:=pos i
  exact⟨hx,divP (subP.mpr hv) hp,divP (subP.mpr ha) (mulP hp hq)⟩
 ·intro i
  obtain⟨hx,hv,ha⟩:=derivs i
  have ht:=hv.const_sub (h-d)
  have hy:=ht.div_const p
  have hz:=((ht.const_mul b).sub ha).div_const (p*q)
  refine⟨?_,?_,?_⟩
  ·rw[show(h-d)*x i-p*x i*recY (h-d) p v i=v i*x i by
      unfold recY; field_simp; ring]
   exact hx
  ·rw[show q*recZ (h-d) p b q v a i-b*recY (h-d) p v i=-a i/p by
      unfold recZ recY; field_simp; ring]
   exact hy
  ·rw[show d*x i-q*recZ (h-d) p b q v a i=
       (b*(-a i)-(b*q*(h-d-v i)-(b+q)*a i-p*d*q*x i))/(p*q) by
      unfold recZ; field_simp; ring]
   exact hz
 ·intro i
  obtain⟨hx,hv,ha⟩:=per i
  simp only[recZ,recY,hx,hv,ha,and_self]
 ·by_contra hn
  have nx:=(not_or.mp hn).1
  have hy:=not_not.mp (not_or.mp (not_or.mp hn).2).1
  have hz:=not_not.mp (not_or.mp (not_or.mp hn).2).2
  obtain⟨ev,ea⟩:=redo (h-d) b hp hq v a
  have hv:v s=v t:=by rw[←ev]; unfold First; rw[hy]
  have ha:a s=a t:=by rw[←ea]; unfold Second First; rw[hy,hz]
  exact ne.elim nx (λ e↦e.elim (λ g↦g hv) (λ g↦g ha))
def OneOrbit (C:Fn→Fn→Fn→Prop):Prop:=
 ∃x y z,C x y z∧
  ∀u v w,C u v w→∃τ:ℝ,∀t:ℝ,
   u t=x (t+τ)∧v t=y (t+τ)∧w t=z (t+τ)
lemma oneOrbit_iff_scalar {h p b d q:ℝ}(hp:0<p) (hq:0<q):
  OneOrbit (IsCycle h p b d q)↔OneOrbit (SC (h-d) p b d q):=by
 constructor
 ·rintro⟨x,y,z,hc,hu⟩
  refine⟨_,_,_,toScalar hp hq hc,?_⟩
  intro u v a hs
  obtain⟨τ,ht⟩:=hu _ _ _ (fromScalar hp hq hs)
  obtain⟨ev,ea⟩:=redo (h-d) b hp hq v a
  refine⟨τ,λ t↦?_⟩
  obtain⟨hx,hy,hz⟩:=ht t
  rw[←ev,←ea]
  simp only[Second,First,hx,hy,hz,and_self]
 ·rintro⟨x,v,a,hc,hu⟩
  refine⟨_,_,_,fromScalar hp hq hc,?_⟩
  intro u y z hs
  obtain⟨τ,ht⟩:=hu _ _ _ (toScalar hp hq hs)
  obtain⟨ey,ez⟩:=undo (h-d) b hp hq y z
  refine⟨τ,λ t↦?_⟩
  obtain⟨hx,hv,ha⟩:=ht t
  rw[←ey,←ez]
  simp only[recY,recZ,hx,hv,ha,and_self]
noncomputable def change(S c:ℝ) (x:Fn):Fn:=λ t↦c*x (t/S)
lemma change_scalar {x v a:Fn}{k p b d q S c P D:ℝ}
  (hs:0<S) (hc:0<c) (matchRate:p*d=c*S^2*(P*D))
  (hcy:SC (S*k) p (S*b) d (S*q) x v a):
  SC k P b D q (change S c x) (change S (1/S) v) (change S (1/S^2) a):=by
 obtain⟨pos,der,⟨T,hT,per⟩,⟨s,t,ne⟩⟩:=hcy
 refine⟨?_,?_,⟨S*T,mulP hs hT,?_⟩,⟨s*S,t*S,?_⟩⟩
 ·intro i
  obtain⟨hx,hv,ha⟩:=pos (i/S)
  unfold change
  refine⟨mulP hc hx,?_,?_⟩
  ·rw[one_div,inv_mul_lt_iff₀ hs]
   exact hv
  ·rw[one_div,inv_mul_lt_iff₀ (sq_pos_of_pos hs)]
   calc
    _<S*b*(S*k-v (i/S)):=ha
    _=_:=by field_simp
 ·intro i
  obtain⟨hx,hv,ha⟩:=der (i/S)
  have dtime:HD (λ t:ℝ↦t/S) (1/S) i:=
   (dId i).div_const S
  unfold change
  refine⟨?_,?_,?_⟩
  ·convert ((hx.comp i dtime).const_mul c) using 1<;>try rfl
   ring
  ·convert ((hv.comp i dtime).const_mul (1/S)) using 1<;>try rfl
   ring
  ·convert ((ha.comp i dtime).const_mul (1/S^2)) using 1<;>try rfl
   rw[matchRate]
   field_simp
 ·intro i
  obtain⟨hx,hv,ha⟩:=per (i/S)
  have hi:(i+S*T)/S=i/S+T:=by field_simp
  simp only[change,hi,hx,hv,ha,and_self]
 ·simp only[change,mulDivR _ hs.ne']
  exact ne.imp (λ h↦(mul_right_inj' hc.ne').not.mpr h)
   (Or.imp (λ h↦(mul_right_inj' (one_div_ne_zero hs.ne')).not.mpr h)
    (λ h↦(mul_right_inj' (one_div_ne_zero (pow_ne_zero 2 hs.ne'))).not.mpr h))
private lemma one_change {k p b d q S c P D:ℝ}
  (hs:0<S) (hc:0<c) (matchRate:p*d=c*S^2*(P*D))
  (ho:OneOrbit (SC (S*k) p (S*b) d (S*q))):
  OneOrbit (SC k P b D q):=by
 obtain⟨x,v,a,hcy,hu⟩:=ho
 refine⟨_,_,_,change_scalar hs hc matchRate hcy,?_⟩
 intro y w z hz
 have matchInv:P*D=c⁻¹*(S⁻¹)^2*(p*d):=by rw[matchRate]; field_simp
 have hi:SC (S⁻¹*(S*k)) P (S⁻¹*(S*b)) D (S⁻¹*(S*q)) y w z:=by
  simpa[hs.ne'] using hz
 obtain⟨τ,hτ⟩:=hu _ _ _ (change_scalar (inv_pos.mpr hs) (inv_pos.mpr hc) matchInv hi)
 refine⟨τ*S,λ i↦?_⟩
 obtain⟨hy,hw,hz'⟩:=hτ (i/S)
 have arg:(i/S)/S⁻¹=i:=by simp[hs.ne']
 have arg2:(i+τ*S)/S=i/S+τ:=by field_simp
 simp only[change,arg] at hy hw hz'
 simp only[change,arg2]
 rw[←hy,←hw,←hz']
 field_simp; simp
def Reduced (m r:ℝ):Prop:=OneOrbit (SC m r r 1 (1-r))
lemma normalize {h p b d q:ℝ}(hp:0<p) (hb:0<b) (hd:0<d) (hq:0<q):
  OneOrbit (IsCycle h p b d q)↔Reduced ((h-d)/(b+q)) (b/(b+q)):=by
 rw[oneOrbit_iff_scalar hp hq]
 unfold Reduced
 have hs:=add_pos hb hq
 have hc:0<p*d/(b*(b+q)):=by positivity
 have hs1:(b+q)*((h-d)/(b+q))=h-d:=by field_simp
 have hs2:(b+q)*(b/(b+q))=b:=by field_simp
 have hs3:(b+q)*(1-b/(b+q))=q:=by field_simp; ring
 constructor
 ·intro H
  apply one_change hs hc (p:=p) (d:=d)
  ·field_simp
  ·rwa[hs1,hs2,hs3]
 ·intro H
  apply one_change (inv_pos.mpr hs) (inv_pos.mpr hc) (p:=b/(b+q)) (d:=1)
  ·field_simp
  ·have hq':(b+q)⁻¹*q=1-b/(b+q):=by field_simp; ring
   rwa[hq',inv_mul_eq_div,inv_mul_eq_div]
lemma reduce_problem:
  (∀h p b d q:ℝ,0<h→0<p→0<b→0<d→0<q→
   b+q<h-d→OneOrbit (IsCycle h p b d q))↔
  (∀m r:ℝ,1<m→0< r→ r<1→Reduced m r):=by
 constructor
 ·intro H m r hm hr hr'
  have hg:0<1-r:=subP.mpr hr'
  have hh:=H (m+1) 1 r 1 (1-r) (by linarith) one_pos hr one_pos hg (by linarith)
  rw[normalize one_pos hr one_pos hg,show r+(1-r)=1 by ring] at hh
  simpa using hh
 ·intro H h p b d q _ hp hb hd hq hh
  rw[normalize hp hb hd hq]
  exact H _ _ ((one_lt_div (add_pos hb hq)).mpr hh) (divP hb (add_pos hb hq))
   ((div_lt_one (add_pos hb hq)).mpr (lt_add_of_pos_right b hq))
lemma project_iff_reduced:
  (type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement)↔
  (∀m r:ℝ,1<m→0< r→ r<1→Reduced m r):=
 reduce_problem
end
section
open Set Filter Topology
def NeutralInequalities (u:ℝ):Prop:=
 ∃A B d t:ℝ,0<A∧0<B∧0<d∧A*t+B*u<0∧u<d*t
lemma multiplier_slope_negative {u:ℝ}(h:NeutralInequalities u):u<0:=by
 obtain⟨A,B,d,t,hA,hB,hd,hc,hp⟩:=h
 by_contra! hu
 have ht:0<t:=posMulR (hu.trans_lt hp) hd.le
 exact hc.not_ge (addNN (mulP hA ht).le (mulNN hB.le hu))
def UpCharts (C:ℝ→ℝ→Prop):Prop:=
 ∀m r:ℝ,1<m→C m r→1< r→∃x s:ℝ,m<x∧C x s∧1≤s
private lemma left_above_one {R:ℝ→ℝ}{u:ℝ}
  (h0:R 0=1) (hd:HD R u 0) (hu:u<0):
  ∀ᶠ t in 𝓝[<] (0:ℝ),1<R t:=by
 filter_upwards[hd.tendsto_slope_zero_left.eventually (gtNhd hu),
  selfNhd] with t h ht
 change t<0 at ht
 simp only[zeroAdd,h0,smEq] at h
 by_contra! hn
 exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.le) (sub_nonpos.mpr hn))
lemma higher_detached {m:ℝ}{C:ℝ→ℝ→Prop}
  (data:∃(M R θ:ℝ→ℝ) (u:ℝ),M 0=m∧R 0=1∧
   HD R u 0∧u<0∧∀ᶠ t in 𝓝 (0:ℝ),C (M t) (R t)∧
    0<θ t∧HD M (θ t*(1-R t)) t):
  ∃x r:ℝ,m<x∧C x r∧1< r:=by
 obtain⟨M,R,θ,u,hm0,hr0,hd,hs,h⟩:=data
 have hleft:=left_above_one hr0 hd hs
 have he:=hleft.and (h.filter_mono nhdsWithin_le_nhds)
 obtain⟨a,ha,hsub⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp he
 change a<0 at ha
 obtain⟨b,hab,hb⟩:=exists_between ha
 have hcont:CtOn M (Icc b 0):=by
  intro t ht
  rcases ht.2.eq_or_lt with rfl | ht'
  ·exact h.self_of_nhds.2.2.continuousAt.continuousWithinAt
  ·exact(hsub ⟨hab.trans_le ht.1,ht'⟩).2.2.2.continuousAt.continuousWithinAt
 obtain⟨c,hc',hsec⟩:=exists_hasDerivAt_eq_slope M (λ t↦θ t*(1-R t)) hb
  hcont (λ t ht↦(hsub ⟨hab.trans ht.1,ht.2⟩).2.2.2)
 have hcb:=hsub (show c∈Ioo a 0 from⟨hab.trans hc'.1,hc'.2⟩)
 have hbb:=hsub (show b∈Ioo a 0 from⟨hab,hb⟩)
 refine⟨M b,R b,?_,hbb.2.1,hbb.1⟩
 have hn:=mulPN hcb.2.2.1 (subN.mpr hcb.1)
 rw[hsec,hm0] at hn
 by_contra! hle
 exact hn.not_ge (div_nonneg (subNN.mpr hle) (subP.mpr hb).le)
def FailG (C:ℝ→ℝ→Prop) (lo:ℝ):Set ℝ:=
 {m | lo≤m∧∃r:ℝ,C m r∧1≤r}
lemma no_failure_of_neutral {C:ℝ→ℝ→Prop}(up:UpCharts C)
  (neutral:∀m:ℝ,1<m→C m 1→∃x r:ℝ,m<x∧C x r∧1≤r)
  {lo:ℝ}(hlo:1<lo) (compact:Cpct (FailG C lo)):
  ¬(FailG C lo).Nonempty:=by
 intro hne
 obtain⟨m,⟨hl,r,hc,hr⟩,hmax⟩:=
  compact.exists_isMaxOn hne (cId.continuousOn)
 have hm:=hlo.trans_le hl
 have bigger:∃x s:ℝ,m<x∧C x s∧1≤s:=by
  rcases hr.eq_or_lt with he | hu
  ·exact neutral m hm (he▸hc)
  ·exact up m r hm hc hu
 obtain⟨x,s,hx,hxc,hs⟩:=bigger
 exact hx.not_ge (maxIff.mp hmax x ⟨hl.trans hx.le,s,hxc,hs⟩)
end
section
namespace Coeff
def denom (d k s:ℝ):=s^2+d*s+k
def numer (d k s:ℝ):=3*d*s^2+(8*k+d^2)*s+3*d*k
def psi (d k x:ℝ):=1/denom d k (1+x)
def theta (d k x:ℝ):=(d*(1+x)+2*k)/denom d k (1+x)^2
private lemma denom_deriv (d k q:ℝ):
  HD (λ x↦denom d k (1+x)) (2*(1+q)+d) q:=by
 have hs:HD (λ x:ℝ↦1+x) 1 q:=(dId q).const_add 1
 apply(((hs.pow 2).add (hs.const_mul d)).add_const k).congr_deriv
 norm_num
lemma psi_deriv {d k q:ℝ}(h:0<denom d k (1+q)):
  HD (psi d k) (-((2*(1+q)+d)/denom d k (1+q)^2)) q:=by
 apply((dConst q (1:ℝ)).div (denom_deriv d k q) h.ne').congr_deriv
 ring
lemma theta_eq {d k q:ℝ}(h:0<denom d k (1+q)):
  theta d k q=(1+q)*deriv (psi d k) q+2*psi d k q:=by
 rw[(psi_deriv h).deriv]
 unfold theta psi
 field_simp
 unfold denom
 ring
lemma theta_deriv {d k q:ℝ}(h:0<denom d k (1+q)):
  HD (theta d k) (-(numer d k (1+q)/denom d k (1+q)^3)) q:=by
 have hs:HD (λ x:ℝ↦1+x) 1 q:=(dId q).const_add 1
 apply(((hs.const_mul d).add_const (2*k)).div ((denom_deriv d k q).pow 2)
  (pow_ne_zero 2 h.ne')).congr_deriv
 have e:numer d k (1+q)=2*(d*(1+q)+2*k)*(2*(1+q)+d)-d*denom d k (1+q):=by
  unfold numer denom
  ring
 rw[e]
 simp only[Pi.pow_apply]
 field_simp
 ring
end Coeff
end
section
namespace Period
open Widen Coeff Function MeasureTheory
def A {o:Orb}(z:VarT o) (t:ℝ):=(o.U t-o.p)*z.yI t-(1+o.q t)*z.qI t-
 z.UI t-(1+o.q t)*z.vI t
def Rdot {o:Orb}(z:VarT o) (t:ℝ):=2*(o.dq t*z.vI t-o.a t*z.qI t)-(1+2*o.q t)*z.R t
def P (p q:ℝ):=(1+q)*(q^2+q+p)
def P' (p q:ℝ):=3*q^2+4*q+1+p
lemma hR {o:Orb}(z:VarT o) (hy:∀t,HD z.yI (z.vI t+z.rate t*o.v t) t) (t:ℝ):
  HD z.R (Rdot z t) t:=by
 apply(((o.hdq t).mul (hy t)).sub ((o.hv t).mul (z.hqI t))).congr_deriv
 simp only[Orb.ddq,Rdot,VarT.R]
 linear_combination-z.lin t
lemma hA {o:Orb}(z:VarT o) {m:ℝ}
  (motion:∀t,o.q t*o.a t-o.U t*o.v t=-o.a t-o.p*o.v t-o.x t+o.p*m)
  (hy:∀t,HD z.yI (z.vI t+z.rate t*o.v t) t)
  (hvI:∀t,HD z.vI (z.aI t+z.rate t*o.a t) t) (t:ℝ):
  HD (A z) (P' o.p (o.q t)*z.qI t+(P o.p (o.q t)-o.p*m)*z.rate t) t:=by
 have hs:=(o.hq t).const_add 1
 apply((((((o.hU t).sub_const o.p).mul (hy t)).sub
  (hs.mul (z.hqI t))).sub (z.hUI t)).sub (hs.mul (hvI t))).congr_deriv
 simp only[Orb.dq,Orb.dU,P,P',z.fact t]
 linear_combination-z.rate t*motion t
lemma split {o:Orb}(z:VarT o) {m:ℝ}
  (motion:∀t,o.q t*o.a t-o.U t*o.v t=-o.a t-o.p*o.v t-o.x t+o.p*m)
  (t:ℝ):
  (P o.p (o.q t)-o.p*m)*z.qI t-o.dq t*A z t=
   z.D t+((1+o.q t)/2-o.dq t)*z.R t+(1+o.q t)/2*Rdot z t:=by
 simp only[P,A,VarT.D,VarT.R,Rdot,Orb.dq,Orb.dU]
 linear_combination z.qI t*motion t
private lemma weighted_algebra {p m d q Q e u A₀ R R' D w w' h h':ℝ}
  (he:w*(P p q-p*m)=q-d) (hd:w'*(P p q-p*m)+w*P' p q=1)
  (hh:h=(1+q)*w'+2*w)
  (hs:(P p q-p*m)*Q-u*A₀=D+((1+q)/2-u)*R+(1+q)/2*R'):
  w'*u*A₀+w*(P' p q*Q+(P p q-p*m)*e)+
   ((h'*u/2-w'*u)*R+(h/2-w)*R')=
   Q+(q-d)*e+(-w')*D+(-(1+q)*w'+u*h')*R/2:=by
 rw[hh]
 linear_combination e*he+Q*hd-w'*hs
def prim {o:Orb}(z:VarT o) (d k t:ℝ):=psi d k (o.q t)*A z t+
 (theta d k (o.q t)/2-psi d k (o.q t))*z.R t
private lemma prim_derivative {o:Orb}(z:VarT o) {m d k:ℝ}
  (he:(1+d)*(d^2+d+o.p)=o.p*m) (hk:k=d^2+d+o.p)
  (motion:∀t,o.q t*o.a t-o.U t*o.v t=-o.a t-o.p*o.v t-o.x t+o.p*m)
  (hy:∀t,HD z.yI (z.vI t+z.rate t*o.v t) t)
  (hvI:∀t,HD z.vI (z.aI t+z.rate t*o.a t) t)
  (t:ℝ) (hden:0<denom d k (1+o.q t)):
  HD (prim z d k) (z.qI t+(o.q t-d)*z.rate t+
   (-deriv (psi d k) (o.q t))*z.D t+
   (-(1+o.q t)*deriv (psi d k) (o.q t)+o.dq t*deriv (theta d k) (o.q t))*z.R t/2) t:=by
 have hw:HD (psi d k) (deriv (psi d k) (o.q t)) (o.q t):=
  (psi_deriv hden).differentiableAt.hasDerivAt
 have ht:HD (theta d k) (deriv (theta d k) (o.q t)) (o.q t):=
  (theta_deriv hden).differentiableAt.hasDerivAt
 have e1:P o.p (o.q t)-o.p*m=(o.q t-d)*denom d k (1+o.q t):=by
  rw[←he,hk]
  unfold P denom
  ring
 have e2:psi d k (o.q t)*(P o.p (o.q t)-o.p*m)=o.q t-d:=by
  rw[e1]
  unfold psi
  field_simp
 have e3:deriv (psi d k) (o.q t)*(P o.p (o.q t)-o.p*m)+psi d k (o.q t)*P' o.p (o.q t)=1:=by
  rw[e1,(psi_deriv hden).deriv]
  unfold psi
  field_simp
  rw[hk]
  unfold denom P'
  ring
 have dw:=hw.comp t (o.hq t)
 have dh:=ht.comp t (o.hq t)
 apply((dw.mul (hA z motion hy hvI t)).add
  (((dh.div_const 2).sub dw).mul (hR z hy t))).congr_deriv
 simp only[Function.comp_apply,Pi.sub_apply]
 exact weighted_algebra e2 e3 (theta_eq hden) (split z motion t)
lemma estimate_of_weight {o:Orb}(z:VarT o) {m d:ℝ}(hp0:0< o.p) (hd:0<d) (he:(1+d)*(d^2+d+o.p)=o.p*m)
  (hs0:∀t,0<1+o.q t)
  (weight:∀t,0< -(1+o.q t)*deriv (psi d (d^2+d+o.p)) (o.q t)+
   o.dq t*deriv (theta d (d^2+d+o.p)) (o.q t))
  (motion:∀t,o.q t*o.a t-o.U t*o.v t=-o.a t-o.p*o.v t-o.x t+o.p*m)
  (py:Per z.yI o.T) (pv:Per z.vI o.T)
  (hy:∀t,HD z.yI (z.vI t+z.rate t*o.v t) t)
  (hvI:∀t,HD z.vI (z.aI t+z.rate t*o.a t) t)
  (ce:Cts z.rate):
  (∫ t in (0:ℝ)..o.T,(z.qI t+o.q t*z.rate t))<d*(∫ t in (0:ℝ)..o.T,z.rate t):=by
 let k:=d^2+d+o.p
 have per:Per (prim z d k) o.T:=by
  intro t
  simp only[prim,A,VarT.R,Orb.dq,o.perU t,o.perq t,o.perv t,z.perqI t,
   z.perUI t,py t,pv t]
 let f:=λ t↦z.qI t+o.q t*z.rate t
 let j:=λ t↦f t-d*z.rate t
 have cf:Cts f:=by
  have cq:Cts o.q:=contIff.mpr λ t↦(o.hq t).continuousAt
  exact(contIff.mpr λ t↦(z.hqI t).continuousAt).add (cq.mul ce)
 have cj:Cts j:=cf.sub (cConst.mul ce)
 let F:=λ t↦∫ s in (0:ℝ)..t,j s
 have dF (t:ℝ):HD F (j t) t:=
  intDer (cj.intervalIntegrable 0 t)
   cj.aestronglyMeasurable.stronglyMeasurableAtFilter cj.continuousAt
 have inc:StrictMono (λ t↦prim z d k t-F t):=by
  apply strictMono_of_deriv_pos
  intro t
  have hs:0<1+o.q t:=hs0 t
  have den:0<denom d k (1+o.q t):=by unfold denom k; positivity
  have hw:0< -deriv (psi d k) (o.q t):=by
   rw[(psi_deriv den).deriv,neg_neg]
   positivity
  have hw':=weight t
  have hr:0≤z.R t:=by
   have pos:=z.posD t
   have pos':=o.posW t
   apply nnMulR _ (o.posE t)
   rw[z.cofactor]
   positivity
  have hd':=(prim_derivative z he (show k=d^2+d+o.p from rfl) motion hy hvI t den).sub (dF t)
  change 0<deriv (prim z d k-F) t
  rw[hd'.deriv]
  unfold j f
  linarith only[mulP hw (z.posD t),mulNN hw'.le hr]
 have hm':=inc o.posT
 have eq:prim z d k o.T=prim z d k 0:=by simpa using per 0
 simp only[eq,F,intSame,subZ,lt_sub_iff_add_lt] at hm'
 change(∫ t in (0:ℝ)..o.T,f t)<_
 have hn:(∫ t in (0:ℝ)..o.T,j t)<0:=by linarith only[hm']
 unfold j at hn
 have cd:Cts (λ t↦d*z.rate t):=cConst.mul ce
 rw[intDiff (cf.intervalIntegrable _ _) (cd.intervalIntegrable _ _),
  intCMul] at hn
 exact subN.mp hn
end Period
end
section
namespace Bridge
open Set Filter Topology Function MeasureTheory Widen Chord
private lemma zero_integral {T:ℝ}{f g:ℝ→ℝ}(pf:Per f T)
  (df:∀t,HD f (g t) t) (cg:Cts g):
  (∫ t in (0:ℝ)..T,g t)=0:=by
 have e:f T=f 0:=by simpa using pf 0
 rw[intFTC (λ t _↦df t)
  (cg.intervalIntegrable 0 T),e,sub_self]
lemma posU (o:Orb) (t:ℝ):0< o.U t:=by
 let f:=λ t↦o.U t*o.W t
 let g:=λ t↦o.x t*o.W t
 have pf:Per f o.T:=by
  intro t
  simp only[f,o.perU t,o.perW t]
 have df (x:ℝ):HD f (g x-f x) x:=by
  apply((o.hU x).mul (o.hW x)).congr_deriv
  unfold g f
  ring
 have pos (x:ℝ):0<g x:=mulP (o.posx x) (o.posW x)
 exact(mul_pos_iff_of_pos_right (o.posW t)).mp
  (filter_pos o.posT pf df (λ x↦(pos x).le) ⟨0,pos 0⟩ t)
lemma slope_lower (o:Orb) {b:ℝ}(hb:b<1) (hp:o.p=b*(1-b)) (t:ℝ):
  -b< o.q t:=by
 let f:=λ x↦(b+o.q x)*o.W x
 have pf:Per f o.T:=by
  intro x
  simp only[f,o.perq x,o.perW x]
 have df (x:ℝ):HD f (o.U x*o.W x-(1-b)*f x) x:=by
  apply(((o.hq x).const_add b).mul (o.hW x)).congr_deriv
  simp only[f,hp]
  ring
 have cf:Cts f:=contIff.mpr λ x↦(df x).continuousAt
 obtain⟨u,_,hmin⟩:=ccIcc.exists_isMinOn
  (Set.nonempty_Icc.mpr (leAddR o.posT.le:(0:ℝ)≤0+o.T))
  cf.continuousOn
 have least (x:ℝ):f u≤f x:=by
  obtain⟨y,hy,he⟩:=pf.exists_mem_Ioc o.posT x 0
  rw[he]
  exact minIff.mp hmin y ⟨hy.1.le,hy.2⟩
 have h:LMin f u:=Filter.Eventually.of_forall least
 have he:=subEq.mp (h.hasDerivAt_eq_zero (df u))
 have hpos:=mulP (posU o u) (o.posW u)
 rw[he] at hpos
 have hu:=posMulR hpos (subP.mpr hb).le
 have ht:0<(b+o.q t)*o.W t:=hu.trans_le (least t)
 linarith only[pos_of_mul_pos_left ht (o.posW t).le]
lemma posRoot {m p:ℝ}(hm:1<m) (hp:0<p):
  ∃d:ℝ,0<d∧P p d=p*m:=by
 have h0:0<m:=zeroLt.trans hm
 have hc:Cts (P p):=by unfold P; fun_prop
 have hlo:P p 0<p*m:=by
  simp only[P,zero_pow (by decide:2≠0),addZ,zeroAdd,oneM]
  exact lt_mul_of_one_lt_right hp hm
 have hi:p*m<P p m:=by
  unfold P
  rw[←subP]
  ring_nf
  positivity
 obtain⟨d,hd,he⟩:=intermediate_value_Ioo h0.le hc.continuousOn
  (show p*m∈Ioo (P p 0) (P p m) from⟨hlo,hi⟩)
 exact⟨d,hd.1,he⟩
def ratio (o:Orb) (t:ℝ):=Real.exp t*o.W t^2*o.dq t/o.v t
lemma ratio_derivative (o:Orb) {t:ℝ}(ht:o.v t≠0):
  HD (ratio o) (Real.exp t*o.W t^2*o.E t/o.v t^2) t:=by
 apply((((Real.hasDerivAt_exp t).mul ((o.hW t).pow 2)).mul (o.hdq t)).div
  (o.hv t) ht).congr_deriv
 simp only[Orb.E,Orb.ddq,Pi.pow_apply,Pi.mul_apply]
 ring
lemma ratio_strictMonoOn (o:Orb) {s:Set ℝ}(hs:Convex ℝ s)
  (hv:∀t∈s,o.v t≠0):SMOn (ratio o) s:=by
 apply strictOnD hs
 ·exact λ t ht↦(ratio_derivative o (hv t ht)).continuousAt.continuousWithinAt
 intro t ht
 have hn:=hv t (intSub ht)
 rw[(ratio_derivative o hn).deriv]
 exact divP (mulP (mulP (expP _) (powP (o.posW t) _)) (o.posE t))
  (sqPos hn)
lemma one_turn (o:Orb) {l r a b:ℝ}
  (hv:∀t∈Ioo l r,o.v t≠0) (ha:a∈Ioo l r) (hb:b∈Ioo l r)
  (za:o.dq a=0) (zb:o.dq b=0):a=b:=by
 apply(ratio_strictMonoOn o (convex_Ioo l r) hv).injOn ha hb
 simp[ratio,za,zb]
structure Arcs (o:Orb) (mid:ℝ) where
 l:ℝ
 r:ℝ
 ascent:(0:ℝ)∈Ioo l r
 descent:mid∈Ioo r (l+o.T)
 vl:o.v l=0
 vr:o.v r=0
 first:∀t∈Ioo l r,o.v t≠0
 second:∀t∈Ioo r (l+o.T),o.v t≠0
 start:o.dq 0=0
 peak:o.dq mid=0
 levels:∀t,o.q 0≤o.q t∧o.q t≤o.q mid
namespace Arcs
lemma locTurn {o:Orb}{mid:ℝ}(a:Arcs o mid) (t:ℝ) (ht:t∈Icc a.l (a.l+o.T)) (hz:o.dq t=0):
  t=0∨t=mid:=by
 have hn:o.v t≠0:=right_ne_zero_of_mul (o.critical hz).ne'
 have left:a.l<t:=ht.1.lt_of_ne (λ e↦hn (e▸a.vl))
 have right:t<a.l+o.T:=ht.2.lt_of_ne (λ e↦hn (by rw[e,o.perv,a.vl]))
 rcases ltTri t a.r with h | h | h
 ·exact .inl (one_turn o a.first ⟨left,h⟩ a.ascent hz a.start)
 ·exact False.elim (hn (by rw[h,a.vr]))
 ·exact .inr (one_turn o a.second ⟨h,right⟩ a.descent hz a.peak)
lemma all_turns {o:Orb}{mid:ℝ}(a:Arcs o mid) (t:ℝ) (hz:o.dq t=0):
  o.q t=o.q 0∨o.q t=o.q mid:=by
 have per:Per (λ x↦(o.q x,o.dq x)) o.T:=by
  intro x
  simp only[Orb.dq,o.perq x,o.perU x]
 obtain⟨x,hx,he⟩:=per.exists_mem_Ioc o.posT t a.l
 have hp:o.q t=o.q x:=argEq Prod.fst he
 have hq:o.dq t=o.dq x:=argEq Prod.snd he
 rw[hp]
 exact(a.locTurn x ⟨hx.1.le,hx.2⟩ (hq.symm.trans hz)).imp
  (argEq o.q) (argEq o.q)
lemma regular {o:Orb}{mid:ℝ}(a:Arcs o mid) (t:ℝ) (ht:t∈Ioo 0 o.T) (hne:t≠mid):
  o.dq t≠0∧o.q 0< o.q t∧o.q t< o.q mid:=by
 have hz:o.dq t≠0:=by
  intro eq
  by_cases h:t≤a.l+o.T
  ·exact(a.locTurn t ⟨(a.ascent.1.trans ht.1).le,h⟩ eq).elim ht.1.ne' hne
  have hs:t-o.T∈Icc a.l (a.l+o.T):=
   ⟨(le_sub_iff_add_le.mpr (le_of_not_ge h)),(subN.mpr ht.2).le.trans
    ((a.ascent.2.trans a.descent.1).trans a.descent.2).le⟩
  have e:o.dq (t-o.T)=0:=by
   have per:Per o.dq o.T:=by
    intro x
    simp only[Orb.dq,o.perq x,o.perU x]
   rw[←per (t-o.T),subAdd,eq]
  have hn:=subN.mpr ht.2
  exact(a.locTurn _ hs e).elim hn.ne (hn.trans (a.ascent.2.trans a.descent.1)).ne
 refine⟨hz,(a.levels t).1.lt_of_ne ?_,(a.levels t).2.lt_of_ne ?_⟩
 ·intro eq
  have h:LMin o.q t:=Filter.Eventually.of_forall λ x↦
   eq.ge.trans (a.levels x).1
  exact hz (h.hasDerivAt_eq_zero (o.hq t))
 ·intro eq
  have h:LMax o.q t:=Filter.Eventually.of_forall λ x↦
   (a.levels x).2.trans eq.ge
  exact hz (h.hasDerivAt_eq_zero (o.hq t))
end Arcs
lemma slope_mean (o:Orb):(∫ t in (0:ℝ)..o.T,o.q t)=0:=by
 apply zero_integral (f:=λ t↦Real.log (o.W t))
 ·intro t
  simp only[o.perW t]
 ·intro t
  apply((o.hW t).log (o.posW t).ne').congr_deriv
  exact mulDivR _ (o.posW t).ne'
 ·exact contIff.mpr λ t↦(o.hq t).continuousAt
lemma peak_positive {o:Orb}{mid:ℝ}(a:Arcs o mid):0< o.q mid:=by
 have cq:Cts o.q:=contIff.mpr λ t↦(o.hq t).continuousAt
 have hm:=a.ascent.2.trans a.descent.1
 have hm':mid< o.T:=a.descent.2.trans (add_lt_of_neg_left _ a.ascent.1)
 by_contra! hn
 have hp:0<∫ t in (0:ℝ)..o.T,-o.q t:=by
  apply intPos o.posT cq.neg.continuousOn
  ·intro t _
   exact neg_nonneg.mpr ((a.levels t).2.trans hn)
  obtain⟨y,hy,hy'⟩:=exists_between hm
  have lt:=(a.regular y ⟨hy,hy'.trans hm'⟩ hy'.ne).2.2
  exact⟨y,⟨hy.le,(hy'.trans hm').le⟩,neg_pos.mpr (lt.trans_le hn)⟩
 rw[intNeg,slope_mean,neg_zero] at hp
 exact(lt_irrefl _ hp)
def Motion (o:Orb) (m:ℝ):Prop:=
 ∀t,o.q t*o.a t-o.U t*o.v t=-o.a t-o.p*o.v t-o.x t+o.p*m
lemma cubic_mean {o:Orb}{m:ℝ}(motion:Motion o m):
  (∫ t in (0:ℝ)..o.T,P o.p (o.q t))=o.p*m*o.T:=by
 let f:=λ t↦o.a t+o.v t+o.p*Real.log (o.x t)+
  o.U t+o.q t+o.q t^2/2
 have pf:Per f o.T:=by
  intro t
  simp only[f,o.pera t,o.perv t,o.perx t,o.perU t,o.perq t]
 have df (t:ℝ):HD f (o.p*m-P o.p (o.q t)) t:=by
  have dx:HD (λ t↦Real.log (o.x t)) (o.v t) t:=by
   apply((o.hx t).log (o.posx t).ne').congr_deriv
   exact mulDivL _ (o.posx t).ne'
  apply((((((o.ha t).add (o.hv t)).add (dx.const_mul o.p)).add (o.hU t)).add
   (o.hq t)).add (((o.hq t).pow 2).div_const 2)).congr_deriv
  rw[motion t]
  unfold P
  ring
 have cq:Cts o.q:=contIff.mpr λ t↦(o.hq t).continuousAt
 have cp:Cts (λ t↦P o.p (o.q t)):=by unfold P; fun_prop
 have z:=zero_integral pf df (cConst.sub cp)
 rw[intDiff intConst (cp.intervalIntegrable _ _),
  intC,smEq] at z
 linarith only[z]
structure PJet {o:Orb}(z:VarT o):Prop where
 cy:Per z.yI o.T
 cv:Per z.vI o.T
 ca:Per z.aI o.T
 dy:∀t,HD z.yI (z.vI t+z.rate t*o.v t) t
 dv:∀t,HD z.vI (z.aI t+z.rate t*o.a t) t
 ce:Cts z.rate
lemma cubic_variation {o:Orb}{z:VarT o}{m:ℝ}
  (motion:Motion o m) (jet:PJet z):
  (∫ t in (0:ℝ)..o.T,(P' o.p (o.q t)*z.qI t+P o.p (o.q t)*z.rate t))=
   o.p*m*(∫ t in (0:ℝ)..o.T,z.rate t):=by
 let f:=λ t↦z.aI t+z.vI t+o.p*z.yI t+z.UI t+(1+o.q t)*z.qI t
 have pf:Per f o.T:=by
  intro t
  simp only[f,jet.ca t,jet.cv t,jet.cy t,o.perq t,z.perUI t,z.perqI t]
 have df (t:ℝ):HD f (o.p*m*z.rate t-
   (P' o.p (o.q t)*z.qI t+P o.p (o.q t)*z.rate t)) t:=by
  apply(((((z.orig t).add (jet.dv t)).add ((jet.dy t).const_mul o.p)).add
   (z.hUI t)).add (((o.hq t).const_add 1).mul (z.hqI t))).congr_deriv
  rw[motion t]
  unfold Orb.dU Orb.dq P' P
  ring
 have cq:Cts o.q:=contIff.mpr λ t↦(o.hq t).continuousAt
 have cQ:Cts z.qI:=contIff.mpr λ t↦(z.hqI t).continuousAt
 have ce:=jet.ce
 have cv:Cts (λ t↦P' o.p (o.q t)*z.qI t+P o.p (o.q t)*z.rate t):=by
  unfold P' P
  fun_prop
 have cc:Cts (λ t↦o.p*m*z.rate t):=cConst.mul ce
 have h:=zero_integral pf df (cc.sub cv)
 rw[intDiff (cc.intervalIntegrable _ _) (cv.intervalIntegrable _ _),
  intCMul] at h
 exact(subEq.mp h).symm
end Bridge
end
section
namespace Physical
open Function MeasureTheory Widen Bridge
def p (b:ℝ):=b*(1-b)
def acc (b m X v a:ℝ):=-a-p b*v-p b*X+p b*m
structure Data (b m u:ℝ) where
 T:ℝ
 X:Fn
 v:Fn
 a:Fn
 w:Fn
 q:Fn
 U:Fn
 yI:Fn
 vI:Fn
 aI:Fn
 qI:Fn
 UI:Fn
 wI:Fn
 rate:Fn
 hb:0<b
 hb':b<1
 posT:0<T
 cycle:SC m b b 1 (1-b) X v a
 perX:Per X T
 perv:Per v T
 pera:Per a T
 perw:Per w T
 perq:Per q T
 perU:Per U T
 peryI:Per yI T
 pervI:Per vI T
 peraI:Per aI T
 perqI:Per qI T
 perUI:Per UI T
 posw:∀t,0<w t
 hw:∀t,HD w (q t*w t) t
 hq:∀t,HD q (U t-p b-q t-q t^2) t
 hU:∀t,HD U (p b*X t-(1+q t)*U t) t
 ce:Cts rate
 hyI:∀t,HD yI (vI t+rate t*v t) t
 hvI:∀t,HD vI (aI t+rate t*a t) t
 haI:∀t,HD aI
  (-aI t-p b*vI t-p b*X t*yI t+rate t*acc b m (X t) (v t) (a t)) t
 hqI:∀t,HD qI
  (UI t-(1+2*q t)*qI t+rate t*(U t-p b-q t-q t^2)) t
 hUI:∀t,HD UI
  (p b*X t*yI t-(1+q t)*UI t-U t*qI t+
   rate t*(p b*X t-(1+q t)*U t)) t
 hwI:∀t,HD wI (qI t*w t+q t*wI t+rate t*q t*w t) t
 jump:wI T=wI 0+u*w 0
 trough:∃s,v s=0∧0<a s∧yI s<0
private lemma const_of_zero {f:Fn}(h:∀t,HD f 0 t) (t s:ℝ):
  f t=f s:=by
 have inc:Monotone f:=
  monoD (f':=λ _↦0) h (λ _↦leR)
 have dec:Antitone f:=
  antitone_of_hasDerivAt_nonpos (f':=λ _↦0) h (λ _↦leR)
 rcases le_total t s with h' | h'
 ·exact leAnti (inc h') (dec h')
 ·exact leAnti (dec h') (inc h')
namespace Data
lemma hX {b m u:ℝ}(d:Data b m u) (t:ℝ):HD d.X (d.v t*d.X t) t:=(d.cycle.2.1 t).1
lemma hv {b m u:ℝ}(d:Data b m u) (t:ℝ):HD d.v (d.a t) t:=(d.cycle.2.1 t).2.1
lemma ha {b m u:ℝ}(d:Data b m u) (t:ℝ):
  HD d.a (acc b m (d.X t) (d.v t) (d.a t)) t:=by
 apply(d.cycle.2.1 t).2.2.congr_deriv
 unfold acc p
 ring
lemma residual {b m u:ℝ}(d:Data b m u) {f:Fn}(pf:Per f d.T)
  (df:∀t,HD f (-(1+d.q t)*f t) t) (t:ℝ):f t=0:=by
 let F:=λ s↦Real.exp s*(d.w s*f s)
 have h (s:ℝ):HD F 0 s:=by
  apply((Real.hasDerivAt_exp s).mul ((d.hw s).mul (df s))).congr_deriv
  simp only[Pi.mul_apply]
  ring
 have e:=const_of_zero h (t+d.T) t
 simp only[F,d.perw t,pf t] at e
 have lt:=Real.exp_lt_exp.mpr (lt_add_of_pos_right t d.posT)
 exact(mulEq.mp (not_not.mp λ hn↦lt.ne' (mul_right_cancel₀ hn e))).resolve_left
  (d.posw t).ne'
def tanV {b m u:ℝ}(d:Data b m u) (t:ℝ):=acc b m (d.X t) (d.v t) (d.a t)-d.q t*d.a t+d.U t*d.v t
lemma tangent_zero {b m u:ℝ}(d:Data b m u) (t:ℝ):d.tanV t=0:=by
 apply d.residual
 ·intro s
  simp only[tanV,d.perX s,d.perv s,d.pera s,d.perq s,d.perU s]
 ·intro s
  have ha':=((((d.ha s).neg.sub ((d.hv s).const_mul (p b))).sub
   ((d.hX s).const_mul (p b))).add_const (p b*m))
  apply((ha'.sub ((d.hq s).mul (d.ha s))).add ((d.hU s).mul (d.hv s))).congr_deriv
  unfold tanV acc
  ring
lemma factor {b m u:ℝ}(d:Data b m u) (t:ℝ):
  d.q t*d.a t-d.U t*d.v t=acc b m (d.X t) (d.v t) (d.a t):=by
 linarith only[show acc b m (d.X t) (d.v t) (d.a t)-d.q t*d.a t+d.U t*d.v t=0
  from d.tangent_zero t]
lemma factor_variation {b m u:ℝ}(d:Data b m u) (t:ℝ):
  d.aI t=d.q t*d.vI t-d.U t*d.yI t:=by
 let f:=λ s↦d.aI s-d.q s*d.vI s+d.U s*d.yI s
 have pf:Per f d.T:=by
  intro s
  simp only[f,d.peraI s,d.perq s,d.pervI s,d.perU s,d.peryI s]
 have df (s:ℝ):HD f (-(1+d.q s)*f s) s:=by
  apply(((d.haI s).sub ((d.hq s).mul (d.hvI s))).add
   ((d.hU s).mul (d.hyI s))).congr_deriv
  simp only[f,←d.factor s]
  ring
 have h:=d.residual pf df t
 unfold f at h
 linarith only[h]
lemma linFact {b m u:ℝ}(d:Data b m u) (t:ℝ):
  -d.aI t-p b*d.vI t-p b*d.X t*d.yI t=
   d.q t*d.aI t-d.U t*d.vI t+d.a t*d.qI t-d.v t*d.UI t:=by
 let f:=λ s↦-d.aI s-p b*d.vI s-p b*d.X s*d.yI s-
  d.q s*d.aI s-d.a s*d.qI s+d.U s*d.vI s+d.v s*d.UI s
 have pf:Per f d.T:=by
  intro s
  simp only[f,d.peraI s,d.perq s,d.pervI s,d.perU s,d.peryI s,
   d.perX s,d.perv s,d.pera s,d.perqI s,d.perUI s]
 have df (s:ℝ):HD f (-(1+d.q s)*f s) s:=by
  have h:=(((d.haI s).neg.sub ((d.hvI s).const_mul (p b))).sub
   (((d.hX s).const_mul (p b)).mul (d.hyI s)))
  apply((((h.sub ((d.hq s).mul (d.haI s))).sub ((d.ha s).mul (d.hqI s))).add
   ((d.hU s).mul (d.hvI s))).add ((d.hv s).mul (d.hUI s))).congr_deriv
  simp only[f,←d.factor s]
  ring
 have h:=d.residual pf df t
 unfold f at h
 linarith only[h]
def W {b m u:ℝ}(d:Data b m u) (t:ℝ):=d.v t*d.vI t-d.a t*d.yI t
lemma hW {b m u:ℝ}(d:Data b m u) (t:ℝ):HD d.W (d.q t*d.W t) t:=by
 apply(((d.hv t).mul (d.hvI t)).sub ((d.ha t).mul (d.hyI t))).congr_deriv
 simp only[W,←d.factor t,d.factor_variation t]
 ring
lemma posW {b m u:ℝ}(d:Data b m u) (t:ℝ):0<d.W t:=by
 obtain⟨s,hv,ha,hy⟩:=d.trough
 have hp:0<d.W s:=by
  rw[W,hv,zero_mul,subP]
  exact mulPN ha hy
 have hf (x:ℝ):HD (λ r↦d.W r/d.w r) 0 x:=by
  apply((d.hW x).div (d.hw x) (d.posw x).ne').congr_deriv
  ring
 have ht:=(const_of_zero hf t s).trans_gt (divP hp (d.posw s))
 exact(div_pos_iff_of_pos_right (d.posw t)).mp ht
lemma moves {b m u:ℝ}(d:Data b m u):∃t,d.v t≠0:=by
 by_contra! hn
 obtain⟨s,_,ha,_⟩:=d.trough
 have h:LMin d.v s:=Filter.Eventually.of_forall λ x↦by rw[hn s,hn x]
 exact ha.ne' (h.hasDerivAt_eq_zero (d.hv s))
def orbit {b m u:ℝ}(d:Data b m u):Orb where
 T:=d.T
 p:=p b
 x:=λ t↦p b*d.X t
 v:=d.v
 a:=d.a
 q:=d.q
 U:=d.U
 W:=d.W
 posT:=d.posT
 posx:=λ t↦mulP (mulP d.hb (subP.mpr d.hb')) (d.cycle.1 t).1
 posW:=d.posW
 perx:=by intro t; simp only[d.perX t]
 perv:=d.perv
 pera:=d.pera
 perq:=d.perq
 perU:=d.perU
 perW:=by intro t; simp only[W,d.perv t,d.pervI t,d.pera t,d.peryI t]
 trough:=d.trough.imp λ _ h↦h.1
 moves:=d.moves
 hx:=by
  intro t
  apply((d.hX t).const_mul (p b)).congr_deriv
  ring
 hv:=d.hv
 ha:=λ t↦(d.ha t).congr_deriv (d.factor t).symm
 hq:=d.hq
 hU:=d.hU
 hW:=d.hW
def variation {b m u:ℝ}(d:Data b m u):VarT d.orbit where
 yI:=d.yI
 vI:=d.vI
 aI:=d.aI
 qI:=d.qI
 UI:=d.UI
 rate:=d.rate
 perqI:=d.perqI
 perUI:=d.perUI
 orient:=λ _↦rfl
 fact:=d.factor_variation
 hqI:=d.hqI
 hUI:=d.hUI
 orig:=by
  intro t
  apply(d.haI t).congr_deriv
  simp only[orbit,d.factor t]
 prod:=by
  intro t
  apply(d.haI t).congr_deriv
  simp only[orbit,d.linFact t,d.factor t]
lemma motion {b m u:ℝ}(d:Data b m u):Motion d.orbit m:=d.factor
lemma jet {b m u:ℝ}(d:Data b m u):PJet d.variation:=
 ⟨d.peryI,d.pervI,d.peraI,d.hyI,d.hvI,d.ce⟩
lemma multiplier {b m u:ℝ}(d:Data b m u):
  (∫ t in (0:ℝ)..d.T,(d.qI t+d.q t*d.rate t))=u:=by
 have cq:=contIff.mpr λ t↦(d.hq t).continuousAt
 have cQ:=contIff.mpr λ t↦(d.hqI t).continuousAt
 have df (t:ℝ):HD (λ s↦d.wI s/d.w s)
   (d.qI t+d.q t*d.rate t) t:=by
  apply((d.hwI t).div (d.hw t) (d.posw t).ne').congr_deriv
  have hw:=d.posw t
  field_simp
  ring
 have ew:d.w d.T=d.w 0:=by simpa using d.perw 0
 rw[intFTC (λ t _↦df t)
  ((cQ.add (cq.mul d.ce)).intervalIntegrable _ _)]
 rw[ew,d.jump]
 have hw:=d.posw 0
 field_simp
 ring
end Data
structure Raw (b m u:ℝ) where
 T:ℝ
 X:Fn
 v:Fn
 a:Fn
 w:Fn
 n:Fn
 r:Fn
 XI:Fn
 vI:Fn
 aI:Fn
 wI:Fn
 nI:Fn
 rI:Fn
 rate:Fn
 hb:0<b
 hb':b<1
 posT:0<T
 cycle:SC m b b 1 (1-b) X v a
 perX:Per X T
 perv:Per v T
 pera:Per a T
 perw:Per w T
 pern:Per n T
 perr:Per r T
 perXI:Per XI T
 pervI:Per vI T
 peraI:Per aI T
 posw:∀t,0<w t
 hw:∀t,HD w (n t-b*w t) t
 hn:∀t,HD n (r t-(1-b)*n t) t
 hr:∀t,HD r (p b*X t*w t-r t) t
 ce:Cts rate
 hXI:∀t,HD XI (vI t*X t+v t*XI t+rate t*(v t*X t)) t
 hvI:∀t,HD vI (aI t+rate t*a t) t
 haI:∀t,HD aI
  (-aI t-p b*vI t-p b*XI t+rate t*acc b m (X t) (v t) (a t)) t
 hwI:∀t,HD wI (nI t-b*wI t+rate t*(n t-b*w t)) t
 hnI:∀t,HD nI (rI t-(1-b)*nI t+rate t*(r t-(1-b)*n t)) t
 hrI:∀t,HD rI
  (p b*XI t*w t+p b*X t*wI t-rI t+rate t*(p b*X t*w t-r t)) t
 jumpw:∀t,wI (t+T)=wI t+u*w t
 jumpn:∀t,nI (t+T)=nI t+u*n t
 jumpr:∀t,rI (t+T)=rI t+u*r t
 trough:∃s,v s=0∧0<a s∧XI s<0
private lemma ratioD {f g:Fn}{x F G d:ℝ}
  (hf:HD f F x) (hg:HD g G x) (hp:0<g x)
  (h:F=d*g x+(f x/g x)*G):
  HD (λ t↦f t/g t) d x:=by
 apply(hf.div hg hp.ne').congr_deriv
 rw[h]
 field_simp
 ring
namespace Raw
def yI {b m u:ℝ}(d:Raw b m u) (t:ℝ):=d.XI t/d.X t
def q {b m u:ℝ}(d:Raw b m u) (t:ℝ):=d.n t/d.w t-b
def U {b m u:ℝ}(d:Raw b m u) (t:ℝ):=d.r t/d.w t
def qI {b m u:ℝ}(d:Raw b m u) (t:ℝ):=(d.nI t-(d.q t+b)*d.wI t)/d.w t
def UI {b m u:ℝ}(d:Raw b m u) (t:ℝ):=(d.rI t-d.U t*d.wI t)/d.w t
lemma posX {b m u:ℝ}(d:Raw b m u) (t:ℝ):0<d.X t:=(d.cycle.1 t).1
lemma XI_eq {b m u:ℝ}(d:Raw b m u) (t:ℝ):d.XI t=d.yI t*d.X t:=
 (divMul _ (d.posX t).ne').symm
lemma n_eq {b m u:ℝ}(d:Raw b m u) (t:ℝ):d.n t=(d.q t+b)*d.w t:=by
 rw[q,subAdd,divMul _ (d.posw t).ne']
lemma r_eq {b m u:ℝ}(d:Raw b m u) (t:ℝ):d.r t=d.U t*d.w t:=(divMul _ (d.posw t).ne').symm
lemma nI_eq {b m u:ℝ}(d:Raw b m u) (t:ℝ):d.nI t=d.qI t*d.w t+(d.q t+b)*d.wI t:=by
 rw[qI,divMul _ (d.posw t).ne',subAdd]
lemma rI_eq {b m u:ℝ}(d:Raw b m u) (t:ℝ):d.rI t=d.UI t*d.w t+d.U t*d.wI t:=by
 rw[UI,divMul _ (d.posw t).ne',subAdd]
lemma hyI {b m u:ℝ}(d:Raw b m u) (t:ℝ):HD d.yI (d.vI t+d.rate t*d.v t) t:=by
 apply ratioD (d.hXI t) (d.cycle.2.1 t).1 (d.posX t)
 change _=_+d.yI t*_
 rw[d.XI_eq t]
 ring
lemma hq {b m u:ℝ}(d:Raw b m u) (t:ℝ):
  HD d.q (d.U t-p b-d.q t-d.q t^2) t:=by
 apply HasDerivAt.sub_const
 apply ratioD (d.hn t) (d.hw t) (d.posw t)
 have he:d.n t/d.w t=d.q t+b:=by rw[q,subAdd]
 rw[he,d.n_eq t,d.r_eq t]
 unfold p
 ring
lemma hU {b m u:ℝ}(d:Raw b m u) (t:ℝ):
  HD d.U (p b*d.X t-(1+d.q t)*d.U t) t:=by
 apply ratioD (d.hr t) (d.hw t) (d.posw t)
 change _=_+d.U t*_
 rw[d.n_eq t,d.r_eq t]
 ring
lemma hqI {b m u:ℝ}(d:Raw b m u) (t:ℝ):HD d.qI
  (d.UI t-(1+2*d.q t)*d.qI t+d.rate t*(d.U t-p b-d.q t-d.q t^2)) t:=by
 apply ratioD ((d.hnI t).sub (((d.hq t).add_const b).mul (d.hwI t)))
  (d.hw t) (d.posw t)
 change _=_+d.qI t*_
 simp only[d.n_eq t,d.r_eq t,d.nI_eq t,d.rI_eq t,p]
 ring
lemma hUI {b m u:ℝ}(d:Raw b m u) (t:ℝ):HD d.UI
  (p b*d.X t*d.yI t-(1+d.q t)*d.UI t-d.U t*d.qI t+
   d.rate t*(p b*d.X t-(1+d.q t)*d.U t)) t:=by
 apply ratioD ((d.hrI t).sub ((d.hU t).mul (d.hwI t)))
  (d.hw t) (d.posw t)
 change _=_+d.UI t*_
 rw[d.XI_eq t,d.n_eq t,d.r_eq t,d.nI_eq t,d.rI_eq t]
 ring
lemma perq {b m u:ℝ}(d:Raw b m u):Per d.q d.T:=by
 intro t
 simp only[q,d.perw t,d.pern t]
lemma perU {b m u:ℝ}(d:Raw b m u):Per d.U d.T:=by
 intro t
 simp only[U,d.perw t,d.perr t]
lemma perqI {b m u:ℝ}(d:Raw b m u):Per d.qI d.T:=by
 intro t
 rw[qI,d.perq t,d.jumpn t,d.jumpw t,d.perw t,d.n_eq t,qI]
 ring
lemma perUI {b m u:ℝ}(d:Raw b m u):Per d.UI d.T:=by
 intro t
 rw[UI,d.perU t,d.jumpr t,d.jumpw t,d.perw t,d.r_eq t,UI]
 ring
def data {b m u:ℝ}(d:Raw b m u):Data b m u where
 T:=d.T
 X:=d.X
 v:=d.v
 a:=d.a
 w:=d.w
 q:=d.q
 U:=d.U
 yI:=d.yI
 vI:=d.vI
 aI:=d.aI
 qI:=d.qI
 UI:=d.UI
 wI:=d.wI
 rate:=d.rate
 hb:=d.hb
 hb':=d.hb'
 posT:=d.posT
 cycle:=d.cycle
 perX:=d.perX
 perv:=d.perv
 pera:=d.pera
 perw:=d.perw
 perq:=d.perq
 perU:=d.perU
 peryI:=by intro t; simp only[yI,d.perXI t,d.perX t]
 pervI:=d.pervI
 peraI:=d.peraI
 perqI:=d.perqI
 perUI:=d.perUI
 posw:=d.posw
 hw:=by
  intro t
  apply(d.hw t).congr_deriv
  rw[d.n_eq t]
  ring
 hq:=d.hq
 hU:=d.hU
 ce:=d.ce
 hyI:=d.hyI
 hvI:=d.hvI
 haI:=by
  intro t
  apply(d.haI t).congr_deriv
  rw[d.XI_eq t]
  ring
 hqI:=d.hqI
 hUI:=d.hUI
 hwI:=by
  intro t
  apply(d.hwI t).congr_deriv
  rw[d.n_eq t,d.nI_eq t]
  ring
 jump:=by simpa only[zeroAdd] using d.jumpw 0
 trough:=by
  obtain⟨s,hv,ha,hX⟩:=d.trough
  exact⟨s,hv,ha,divNeg hX (d.posX s)⟩
end Raw
end Physical
end
section
namespace Physical
open Function Filter Topology
abbrev Surf:=ℝ×ℝ→ℝ
def base (F:Surf) (t:ℝ):=F (0,t)
def vary (F:Surf) (t:ℝ):=fderiv ℝ F (0,t) (1,0)
def Smooth (F:Surf):=∀t:ℝ,CDAt ℝ 2 F (0,t)
def Repeats (F:Surf) (T:ℝ):=
 ∀ᶠ s in 𝓝 (0:ℝ),Per (λ t↦F (s,t)) T
def Floquet (F:Surf) (T:ℝ) (R:Fn):=
 ∀ᶠ s in 𝓝 (0:ℝ),∀t,F (s,t+T)=R s*F (s,t)
def Solves (F:Surf) (scale:Fn) (rhs:Surf):Prop:=
 ∀ᶠ s in 𝓝 (0:ℝ),∀t,HD (λ x↦F (s,x)) (scale s*rhs (s,t)) t
lemma Smooth.diff {F:Surf}(h:Smooth F) (t:ℝ):
  HD (λ s↦F (s,t)) (vary F t) 0:=
 ((h t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
  ((dId (0:ℝ)).prodMk (dConst 0 t)) rfl
lemma Repeats.base_per {F:Surf}{T:ℝ}(h:Repeats F T):Per (base F) T:=h.self_of_nhds
lemma Repeats.var_per {F:Surf}{T:ℝ}(h:Repeats F T) (hs:Smooth F):Per (vary F) T:=by
 intro t
 apply(hs.diff (t+T)).unique
 apply(hs.diff t).congr_of_eventuallyEq
 exact h.mono λ _ hp↦hp t
lemma Floquet.base_per {F:Surf}{T:ℝ}{R:Fn}(h:Floquet F T R) (hr:R 0=1):Per (base F) T:=by
 intro t
 simpa only[base,hr,oneM] using h.self_of_nhds t
lemma Floquet.jump {F:Surf}{T:ℝ}{R:Fn}{u:ℝ}(h:Floquet F T R) (hs:Smooth F)
  (hR:HD R u 0) (hr:R 0=1) (t:ℝ):
  vary F (t+T)=vary F t+u*base F t:=by
 apply(hs.diff (t+T)).unique
 apply((hR.mul (hs.diff t)).congr_deriv ?_).congr_of_eventuallyEq
 ·exact h.mono λ _ hp↦hp t
 ·simp only[base,hr,oneM,add_comm]
lemma Solves.at_zero {F G:Surf}{c:Fn}(h:Solves F c G) (hc:c 0=1) (t:ℝ):
  HD (base F) (G (0,t)) t:=by
 exact(h.self_of_nhds t).congr_deriv (by rw[hc,oneM])
lemma Solves.linearize {F G:Surf}{e:ℝ}{c:Fn}(h:Solves F c G) (hs:Smooth F)
  (hc:c 0=1) (dc:HD c e 0) {t B:ℝ}
  (dG:HD (λ s↦G (s,t)) B 0):
  HD (vary F) (B+e*G (0,t)) t:=by
 have h0:=hs t
 have ds:DiffAt ℝ (fderiv ℝ F) (0,t):=
  (h0.fderiv_right (m:=1) leR).differentiableAt one_ne_zero
 have dif:∀ᶠ s in 𝓝 (0:ℝ),DiffAt ℝ F (s,t):=by
  have hc':CtAt (λ s:ℝ↦(s,t)) 0:=
   cAtId.prodMk cAtC
  exact(hc'.tendsto.eventually (h0.eventually (by simp))).mono
   λ _ hh↦hh.differentiableAt (by simp)
 have hp:(λ s:ℝ↦fderiv ℝ F (s,t) (0,1))=ᶠ[𝓝 0]
   (λ s↦c s*G (s,t)):=by
  filter_upwards[dif,h] with s hd ho
  exact(hd.hasFDerivAt.comp_hasDerivAt_of_eq t
   ((dConst t s).prodMk (dId t)) rfl).unique (ho t)
 have x:=ds.hasFDerivAt.comp_hasDerivAt_of_eq 0
  ((dId (0:ℝ)).prodMk (dConst 0 t)) rfl
 have y:=ds.hasFDerivAt.comp_hasDerivAt_of_eq t
  ((dConst t (0:ℝ)).prodMk (dId t)) rfl
 have hs':=h0.isSymmSndFDerivAt (by simp) (0,1) (1,0)
 have he:=(x.clm_apply (dConst (0:ℝ) ((0,1):ℝ×ℝ))).unique
  ((dc.mul dG).congr_of_eventuallyEq hp)
 apply(y.clm_apply (dConst t ((1,0):ℝ×ℝ))).congr_deriv
 simp only[map_zero,addZ,hc,oneM] at he⊢
 exact hs'.trans (he.trans (add_comm _ _))
structure Fam (b:ℝ) (M R:Fn) where
 T:ℝ
 scale:Fn
 e:ℝ
 X:Surf
 v:Surf
 a:Surf
 w:Surf
 n:Surf
 r:Surf
 hb:0<b
 hb':b<1
 posT:0<T
 unit:scale 0=1
 dc:HD scale e 0
 pos:∀t,0<X (0,t)∧v (0,t)<M 0∧a (0,t)<b*(M 0-v (0,t))
 posw:∀t,0<w (0,t)
 sX:Smooth X
 sv:Smooth v
 sa:Smooth a
 sw:Smooth w
 sn:Smooth n
 sr:Smooth r
 perX:Repeats X T
 perv:Repeats v T
 pera:Repeats a T
 perw:Floquet w T R
 pern:Floquet n T R
 perr:Floquet r T R
 hX:Solves X scale (λ z↦v z*X z)
 hv:Solves v scale a
 ha:Solves a scale (λ z↦acc b (M z.1) (X z) (v z) (a z))
 hw:Solves w scale (λ z↦n z-b*w z)
 hn:Solves n scale (λ z↦r z-(1-b)*n z)
 hr:Solves r scale (λ z↦p b*X z*w z-r z)
 trough:∃t,v (0,t)=0∧0<a (0,t)∧vary X t<0
namespace Fam
lemma cycle {b m:ℝ}{M R:Fn}(f:Fam b M R) (hm:M 0=m):
  SC m b b 1 (1-b) (base f.X) (base f.v) (base f.a):=by
 subst m
 refine⟨f.pos,?_,⟨f.T,f.posT,λ t↦
  ⟨f.perX.base_per t,f.perv.base_per t,f.pera.base_per t⟩⟩,?_⟩
 ·intro t
  refine⟨f.hX.at_zero f.unit t,f.hv.at_zero f.unit t,?_⟩
  apply(f.ha.at_zero f.unit t).congr_deriv
  simp only[base,acc,p]
  ring
 ·obtain⟨s,_,ha,_⟩:=f.trough
  by_contra! h
  have hmin:LMin (base f.v) s:=
   Filter.Eventually.of_forall λ t↦(h s t).2.1.le
  exact ha.ne' (hmin.hasDerivAt_eq_zero (f.hv.at_zero f.unit s))
lemma ha_chart {b:ℝ}{M R:Fn}(f:Fam b M R) (hM:HD M 0 0) (t:ℝ):
  HD (λ s↦acc b (M s) (f.X (s,t)) (f.v (s,t)) (f.a (s,t)))
   (-vary f.a t-p b*vary f.v t-p b*vary f.X t) 0:=by
 apply((((f.sa.diff t).neg.sub ((f.sv.diff t).const_mul (p b))).sub
  ((f.sX.diff t).const_mul (p b))).add (hM.const_mul (p b))).congr_deriv
 ring
def raw {b m u:ℝ}{M R:Fn}(f:Fam b M R) (hM:HD M 0 0) (hR:HD R u 0)
  (hm:M 0=m) (hr:R 0=1):Raw b m u where
 T:=f.T
 X:=base f.X
 v:=base f.v
 a:=base f.a
 w:=base f.w
 n:=base f.n
 r:=base f.r
 XI:=vary f.X
 vI:=vary f.v
 aI:=vary f.a
 wI:=vary f.w
 nI:=vary f.n
 rI:=vary f.r
 rate:=λ _↦f.e
 hb:=f.hb
 hb':=f.hb'
 posT:=f.posT
 cycle:=f.cycle hm
 perX:=f.perX.base_per
 perv:=f.perv.base_per
 pera:=f.pera.base_per
 perw:=f.perw.base_per hr
 pern:=f.pern.base_per hr
 perr:=f.perr.base_per hr
 perXI:=f.perX.var_per f.sX
 pervI:=f.perv.var_per f.sv
 peraI:=f.pera.var_per f.sa
 posw:=f.posw
 hw:=f.hw.at_zero f.unit
 hn:=f.hn.at_zero f.unit
 hr:=f.hr.at_zero f.unit
 ce:=cConst
 hXI:=λ t↦f.hX.linearize f.sX f.unit f.dc ((f.sv.diff t).mul (f.sX.diff t))
 hvI:=λ t↦f.hv.linearize f.sv f.unit f.dc (f.sa.diff t)
 haI:=by
  intro t
  apply(f.ha.linearize f.sa f.unit f.dc (f.ha_chart hM t)).congr_deriv
  simp only[base,hm]
 hwI:=λ t↦f.hw.linearize f.sw f.unit f.dc
  ((f.sn.diff t).sub ((f.sw.diff t).const_mul b))
 hnI:=λ t↦f.hn.linearize f.sn f.unit f.dc
  ((f.sr.diff t).sub ((f.sn.diff t).const_mul (1-b)))
 hrI:=λ t↦f.hr.linearize f.sr f.unit f.dc
  ((((f.sX.diff t).const_mul (p b)).mul (f.sw.diff t)).sub (f.sr.diff t))
 jumpw:=f.perw.jump f.sw hR hr
 jumpn:=f.pern.jump f.sn hR hr
 jumpr:=f.perr.jump f.sr hR hr
 trough:=f.trough
end Fam
end Physical
end
section
namespace Orient
open Set Filter Function Topology MeasureTheory
structure Smpl where
 T:ℝ
 shift:ℝ
 x:ℝ→ℝ
 v:ℝ→ℝ
 a:ℝ→ℝ
 A:ℝ→ℝ
 B:ℝ→ℝ
 G:ℝ→ℝ
 h:ℝ→ℝ
 i:ℝ→ℝ
 j:ℝ→ℝ
namespace Smpl
def p (b:ℝ):=b*(1-b)
def g (s:Smpl) (m b t:ℝ):=-s.a t-p b*s.v t-s.x t+p b*m
structure Eqs (s:Smpl) (m b ρ μ:ℝ):Prop where
 hb:0<b
 hb':b≤1/2
 hm:1<m
 hr:0<ρ
 hT:0<s.T
 trough:s.v 0=0
 up:0<s.a 0
 posx:∀t,0<s.x t
 posA:∀t,0<s.A t
 posB:∀t,0<s.B t
 posG:∀t,0<s.G t
 px:Per s.x s.T
 pv:Per s.v s.T
 pa:Per s.a s.T
 eA:∀t,s.A (t+s.T)=ρ⁻¹*s.A t
 eB:∀t,s.B (t+s.T)=ρ⁻¹*s.B t
 eG:∀t,s.G (t+s.T)=ρ⁻¹*s.G t
 eh:∀t,s.h (t+s.T)=s.h t+s.shift*s.v t
 ei:∀t,s.i (t+s.T)=s.i t+s.shift*s.a t
 ej:∀t,s.j (t+s.T)=s.j t+s.shift*s.g m b t
 dx:∀t,HD s.x (s.x t*s.v t) t
 dv:∀t,HD s.v (s.a t) t
 da:∀t,HD s.a (s.g m b t) t
 dA:∀t,HD s.A (s.A t-s.x t*s.G t) t
 dB:∀t,HD s.B ((1-b)*s.B t-s.A t) t
 dG:∀t,HD s.G (b*s.G t-s.B t) t
 dh:∀t,HD s.h (s.i t) t
 di:∀t,HD s.i (s.j t) t
 dj:∀t,HD s.j (p b*μ-s.j t-p b*s.i t-s.x t*s.h t) t
def W (s:Smpl) (t:ℝ):=s.v t*s.i t-s.a t*s.h t
def U (s:Smpl) (m b t:ℝ):=s.v t*s.j t-s.g m b t*s.h t
def V (s:Smpl) (m b t:ℝ):=s.a t*s.j t-s.g m b t*s.i t
def C (s:Smpl) (m b t:ℝ):=s.U m b t+s.W t
def D (s:Smpl) (m b t:ℝ):=s.V m b t+(1-b)*s.U m b t+(1-b)^2*s.W t
def H (s:Smpl) (b t:ℝ):=s.B t*s.v t+s.G t*(s.a t+(1-b)*s.v t)
def L (s:Smpl) (m b t:ℝ):=
 s.A t*s.W t+s.B t*s.C m b t+s.G t*s.D m b t
def w (s:Smpl) (b t:ℝ):=
 s.G t*s.a t^2+
  (s.A t/2+3*p b*(s.B t+(1/2-b)*s.G t))*s.v t^2
def W₀ (s:Smpl) (t:ℝ):=s.v t^2-3*s.a t
def U₀ (s:Smpl) (m b t:ℝ):=2*s.v t*s.a t-3*s.g m b t
def V₀ (s:Smpl) (m b t:ℝ):=2*s.a t^2-s.g m b t*s.v t
def C₀ (s:Smpl) (m b t:ℝ):=s.U₀ m b t+s.W₀ t
def D₀ (s:Smpl) (m b t:ℝ):=s.V₀ m b t+(1-b)*s.U₀ m b t+(1-b)^2*s.W₀ t
def P (s:Smpl) (m b t:ℝ):=
 s.A t*s.W₀ t+s.B t*s.C₀ m b t+s.G t*s.D₀ m b t+
  (((1-b)*s.G t+s.B t)/2+p b*s.G t)*s.v t^2
def J (s:Smpl) (m b μ t:ℝ):=3*m*s.L m b t-μ*s.P m b t
namespace Eqs
lemma dg {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):
  HD (s.g m b) (-s.g m b t-p b*s.a t-s.x t*s.v t) t:=by
 apply((((e.da t).neg.sub ((e.dv t).const_mul (p b))).sub (e.dx t)).add_const
  (p b*m)).congr_deriv
 ring
lemma dW {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD s.W (s.C m b t-s.W t) t:=by
 apply(((e.dv t).mul (e.di t)).sub ((e.da t).mul (e.dh t))).congr_deriv
 unfold C W U
 ring
lemma dU {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.U m b)
  (s.V m b t-s.U m b t-p b*s.W t+p b*μ*s.v t) t:=by
 apply(((e.dv t).mul (e.dj t)).sub ((e.dg t).mul (e.dh t))).congr_deriv
 unfold U V W
 ring
lemma dV {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.V m b)
  (-s.V m b t+s.x t*s.W t+p b*μ*s.a t) t:=by
 apply(((e.da t).mul (e.dj t)).sub ((e.dg t).mul (e.di t))).congr_deriv
 unfold V W
 ring
lemma dC {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.C m b)
  (s.D m b t-(1-b)*s.C m b t+p b*μ*s.v t) t:=by
 apply((e.dU t).add (e.dW t)).congr_deriv
 unfold C D p
 ring
lemma dD {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.D m b)
  (s.x t*s.W t-b*s.D m b t+p b*μ*(s.a t+(1-b)*s.v t)) t:=by
 apply(((e.dV t).add ((e.dU t).const_mul (1-b))).add
  ((e.dW t).const_mul ((1-b)^2))).congr_deriv
 unfold D C p
 ring
lemma dL {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.L m b) (p b*μ*s.H b t) t:=by
 apply((((e.dA t).mul (e.dW t)).add ((e.dB t).mul (e.dC t))).add
  ((e.dG t).mul (e.dD t))).congr_deriv
 unfold H
 ring
lemma dW₀ {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD s.W₀ (s.C₀ m b t-s.W₀ t) t:=by
 apply(((e.dv t).pow 2).sub ((e.da t).const_mul 3)).congr_deriv
 unfold C₀ W₀ U₀
 ring
def forcing (s:Smpl) (m b t:ℝ):=3*p b*m-s.a t-2*p b*s.v t
lemma dU₀ {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.U₀ m b)
  (s.V₀ m b t-s.U₀ m b t-p b*s.W₀ t+forcing s m b t*s.v t) t:=by
 apply((((e.dv t).const_mul 2).mul (e.da t)).sub
  ((e.dg t).const_mul 3)).congr_deriv
 unfold U₀ V₀ W₀ forcing g
 ring
lemma dV₀ {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.V₀ m b)
  (-s.V₀ m b t+s.x t*s.W₀ t+forcing s m b t*s.a t) t:=by
 apply((((e.da t).pow 2).const_mul 2).sub ((e.dg t).mul (e.dv t))).congr_deriv
 unfold V₀ W₀ forcing g
 ring
lemma dC₀ {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.C₀ m b)
  (s.D₀ m b t-(1-b)*s.C₀ m b t+forcing s m b t*s.v t) t:=by
 apply((e.dU₀ t).add (e.dW₀ t)).congr_deriv
 unfold C₀ D₀ p
 ring
lemma dD₀ {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.D₀ m b)
  (s.x t*s.W₀ t-b*s.D₀ m b t+forcing s m b t*(s.a t+(1-b)*s.v t)) t:=by
 apply(((e.dV₀ t).add ((e.dU₀ t).const_mul (1-b))).add
  ((e.dW₀ t).const_mul ((1-b)^2))).congr_deriv
 unfold D₀ C₀ p
 ring
lemma dP {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.P m b) (3*p b*m*s.H b t-s.w b t) t:=by
 have dR:=((((e.dG t).const_mul (1-b)).add (e.dB t)).div_const 2).add
  ((e.dG t).const_mul (p b))
 apply(((((e.dA t).mul (e.dW₀ t)).add ((e.dB t).mul (e.dC₀ t))).add
  ((e.dG t).mul (e.dD₀ t))).add (dR.mul ((e.dv t).pow 2))).congr_deriv
 unfold H w forcing p
 simp only[Pi.add_apply,Pi.pow_apply]
 ring
lemma dJ {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):HD (s.J m b μ) (μ*s.w b t) t:=by
 apply(((e.dL t).const_mul (3*m)).sub ((e.dP t).const_mul μ)).congr_deriv
 ring
lemma pg {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ):Per (s.g m b) s.T:=by
 intro t
 simp only[g,e.pa t,e.pv t,e.px t]
lemma pW {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ):Per s.W s.T:=by
 intro t
 simp only[W,e.pv t,e.pa t,e.eh t,e.ei t]
 ring
lemma pU {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ):Per (s.U m b) s.T:=by
 intro t
 simp only[U,e.pv t,e.pg t,e.eh t,e.ej t]
 ring
lemma pV {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ):Per (s.V m b) s.T:=by
 intro t
 simp only[V,e.pa t,e.pg t,e.ei t,e.ej t]
 ring
lemma pC {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ):Per (s.C m b) s.T:=by
 intro t
 simp only[C,e.pU t,e.pW t]
lemma pD {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ):Per (s.D m b) s.T:=by
 intro t
 simp only[D,e.pV t,e.pU t,e.pW t]
lemma eL {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):s.L m b (t+s.T)=ρ⁻¹*s.L m b t:=by
 simp only[L,e.eA t,e.eB t,e.eG t,e.pW t,e.pC t,e.pD t]
 ring
lemma eP {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):s.P m b (t+s.T)=ρ⁻¹*s.P m b t:=by
 simp only[P,C₀,D₀,W₀,U₀,V₀,e.eA t,e.eB t,e.eG t,e.pg t,e.pv t,e.pa t]
 ring
lemma eJ {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (t:ℝ):s.J m b μ (t+s.T)=ρ⁻¹*s.J m b μ t:=by
 simp only[J,e.eL t,e.eP t]
 ring
lemma continuous_w {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ):Cts (s.w b):=by
 have cG:=contIff.mpr λ t↦(e.dG t).continuousAt
 have cA:=contIff.mpr λ t↦(e.dA t).continuousAt
 have cB:=contIff.mpr λ t↦(e.dB t).continuousAt
 have ca:=contIff.mpr λ t↦(e.da t).continuousAt
 have cv:=contIff.mpr λ t↦(e.dv t).continuousAt
 unfold w
 fun_prop
lemma integral_pos {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ):0<∫ t in (0:ℝ)..s.T,s.w b t:=by
 apply intPos e.hT e.continuous_w.continuousOn
 ·intro t _
  have hp:0<p b:=mulP e.hb (by linarith only[e.hb'])
  have hb:0≤1/2-b:=subNN.mpr e.hb'
  have hA:=e.posA t
  have hB:=e.posB t
  have hG:=e.posG t
  unfold w
  positivity
 ·refine⟨0,⟨leR,e.hT.le⟩,?_⟩
  simp only[w,e.trough,zero_pow (by decide:2≠0),mulZ,addZ]
  exact mulP (e.posG 0) (powP e.up _)
lemma K3 {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ):(ρ⁻¹-1)*s.J m b μ 0=μ*(∫ t in (0:ℝ)..s.T,s.w b t):=by
 have hj:=e.eJ 0
 rw[zeroAdd] at hj
 have cw:Cts (λ t↦μ*s.w b t):=cConst.mul e.continuous_w
 have hi:=intFTC
  (f:=s.J m b μ) (f':=λ t↦μ*s.w b t)
  (λ t _↦e.dJ t) (cw.intervalIntegrable 0 s.T)
 rw[hj,intCMul] at hi
 rw[hi]
 ring
lemma neutral {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (hr:ρ=1):μ=0:=by
 have h:=e.K3
 rw[hr,inv_one,sub_self,zero_mul] at h
 exact(mulEq.mp h.symm).resolve_right e.integral_pos.ne'
lemma factor_at {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (h:0<s.J m b μ 0):
  ∃θ:ℝ,0<θ∧μ=θ*(1-ρ):=by
 let I:=∫ t in (0:ℝ)..s.T,s.w b t
 have hI:0<I:=e.integral_pos
 have hr:=e.hr
 refine⟨s.J m b μ 0/(ρ*I),by positivity,?_⟩
 have he:(ρ⁻¹-1)*s.J m b μ 0=μ*I:=e.K3
 field_simp at he⊢
 linarith only[he]
end Eqs
private def Upper (f g h:ℝ→ℝ) (M:ℝ):Prop:=
 ∀t,f t≤M∧g t≤M∧h t≤M
private lemma peak {T S:ℝ}{f g h u v w:ℝ→ℝ}(hT:0<T)
  (pf:Per f T) (pg:Per g T) (ph:Per h T)
  (df:∀t,HD f (u t) t) (dg:∀t,HD g (v t) t)
  (dh:∀t,HD h (w t) t)
  (sf:∀t,u t=0→0<f t→0<g t)
  (sg:∀t,v t=0→0<g t→0<h t)
  (sh:∀t,w t=0→0<h t→0<f t)
  (sum:∀t,f t+g t+h t=S):
  ∃M:ℝ,Upper f g h M∧(0<M→∀N,Upper (-f) (-g) (-h) N→M-N<S):=by
 let r:=λ t↦max (f t) (max (g t) (h t))
 have cf:=contIff.mpr λ t↦(df t).continuousAt
 have cg:=contIff.mpr λ t↦(dg t).continuousAt
 have ch:=contIff.mpr λ t↦(dh t).continuousAt
 have cr:Cts r:=cf.max (cg.max ch)
 have pr:Per r T:=by intro t; simp only[r,pf t,pg t,ph t]
 obtain⟨x,_,hmax⟩:=ccIcc.exists_isMaxOn
  (nonempty_Icc.mpr (leAddR hT.le:(0:ℝ)≤0+T)) cr.continuousOn
 have ub:Upper f g h (r x):=by
  intro t
  obtain⟨z,hz,he⟩:=pr.exists_mem_Ioc hT t 0
  have ht:r t≤r x:=he.trans_le (maxIff.mp hmax z ⟨hz.1.le,hz.2⟩)
  exact⟨(leMaxL _ _).trans ht,(leMaxL _ _).trans ((leMaxR _ _).trans ht),
   (leMaxR _ _).trans ((leMaxR _ _).trans ht)⟩
 refine⟨r x,ub,?_⟩
 intro pos N lb
 obtain⟨lf,lg,lh⟩:=lb x
 simp only[Pi.neg_apply] at lf lg lh
 rcases max_choice (f x) (max (g x) (h x)) with a|a
 ·have eq:r x=f x:=a
  have loc:LMax f x:=Eventually.of_forall λ t↦(ub t).1.trans_eq eq
  have sig:=sf x (loc.hasDerivAt_eq_zero (df x)) (pos.trans_eq eq)
  linarith only[eq,sig,lh,sum x]
 ·rcases max_choice (g x) (h x) with k|k
  ·have eq:r x=g x:=a.trans k
   have loc:LMax g x:=Eventually.of_forall λ t↦(ub t).2.1.trans_eq eq
   have sig:=sg x (loc.hasDerivAt_eq_zero (dg x)) (pos.trans_eq eq)
   linarith only[eq,sig,lf,sum x]
  ·have eq:r x=h x:=a.trans k
   have loc:LMax h x:=Eventually.of_forall λ t↦(ub t).2.2.trans_eq eq
   have sig:=sh x (loc.hasDerivAt_eq_zero (dh x)) (pos.trans_eq eq)
   linarith only[eq,sig,lg,sum x]
private lemma conservative {T S:ℝ}{f g h u v w:ℝ→ℝ}(hT:0<T)
  (pf:Per f T) (pg:Per g T) (ph:Per h T)
  (df:∀t,HD f (u t) t) (dg:∀t,HD g (v t) t)
  (dh:∀t,HD h (w t) t)
  (sf:∀t,u t=0→∃a b:ℝ,0<a∧0<b∧a*f t=b*g t)
  (sg:∀t,v t=0→∃a b:ℝ,0<a∧0<b∧a*g t=b*h t)
  (sh:∀t,w t=0→∃a b:ℝ,0<a∧0<b∧a*h t=b*f t)
  (sum:∀t,f t+g t+h t=S):
  (∀t,0≤f t∧0≤g t∧0≤h t)∨(∀t,f t≤0∧g t≤0∧h t≤0):=by
 have pos {a b:ℝ}(eq:∃i j:ℝ,0< i∧0<j∧i*a=j*b) (ha:0<a):
   0<b:=by
  obtain⟨i,j,hi,hj,he⟩:=eq
  exact posMulR ((mulP hi ha).trans_eq he) hj.le
 have neg {a b d:ℝ}(eq:d=0→∃i j:ℝ,0< i∧0<j∧i*a=j*b)
   (hz:-d=0) (ha:0< -a):0< -b:=by
  obtain⟨i,j,hi,hj,he⟩:=eq (neg_eq_zero.mp hz)
  exact pos ⟨i,j,hi,hj,by rw[mul_neg,mul_neg,he]⟩ ha
 obtain⟨M,up,top⟩:=peak hT pf pg ph df dg dh (λ t y↦pos (sf t y))
  (λ t y↦pos (sg t y)) (λ t y↦pos (sh t y)) sum
 have negsum (t:ℝ):(-f) t+(-g) t+(-h) t=-S:=by
  simp only[Pi.neg_apply]
  linarith only[sum t]
 have pn {k:ℝ→ℝ}(pk:Per k T):Per (-k) T:=by
  intro t
  simp only[Pi.neg_apply,pk t]
 obtain⟨N,lo,bot⟩:=peak hT (pn pf) (pn pg) (pn ph)
  (λ t↦(df t).neg) (λ t↦(dg t).neg) (λ t↦(dh t).neg)
  (λ t↦neg (sf t)) (λ t↦neg (sg t)) (λ t↦neg (sh t)) negsum
 by_cases un:M≤0
 ·right
  intro t
  obtain⟨a,b,c⟩:=up t
  exact⟨a.trans un,b.trans un,c.trans un⟩
 left
 have hn:N≤0:=by
  by_contra! hn
  have h₁:=top (lt_of_not_ge un) N lo
  have h₂:=bot hn M (by simpa only[neg_neg] using up)
  linarith only[h₁,h₂]
 intro t
 obtain⟨a,b,c⟩:=lo t
 exact⟨neg_nonpos.mp (a.trans hn),neg_nonpos.mp (b.trans hn),neg_nonpos.mp (c.trans hn)⟩
namespace Eqs
lemma conserved {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (hr:ρ=1) (t:ℝ):s.L m b t=s.L m b 0:=by
 have d (x:ℝ):HD (s.L m b) 0 x:=by
  simpa only[e.neutral hr,mulZ,zero_mul] using e.dL x
 have hi:=intFTC
  (f:=s.L m b) (f':=λ _↦(0:ℝ)) (λ u _↦d u)
  (intConst (a:=(0:ℝ)) (b:=t) (μ:=volume))
 rw[intZ] at hi
 exact subEq.mp hi.symm
lemma sign {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (hr:ρ=1):
  (∀t,0≤s.A t*s.W t∧0≤s.B t*s.C m b t∧0≤s.G t*s.D m b t)∨
  (∀t,s.A t*s.W t≤0∧s.B t*s.C m b t≤0∧s.G t*s.D m b t≤0):=by
 let α:=λ t↦s.A t*s.W t
 let β:=λ t↦s.B t*s.C m b t
 let γ:=λ t↦s.G t*s.D m b t
 have pf:Per α s.T:=by
  intro t
  simp only[α,e.eA t,e.pW t,hr,inv_one,oneM]
 have pg:Per β s.T:=by
  intro t
  simp only[β,e.eB t,e.pC t,hr,inv_one,oneM]
 have ph:Per γ s.T:=by
  intro t
  simp only[γ,e.eG t,e.pD t,hr,inv_one,oneM]
 have df (t:ℝ):HD α (s.A t*s.C m b t-s.x t*s.G t*s.W t) t:=by
  apply((e.dA t).mul (e.dW t)).congr_deriv
  ring
 have dg (t:ℝ):HD β (s.B t*s.D m b t-s.A t*s.C m b t) t:=by
  apply((e.dB t).mul (e.dC t)).congr_deriv
  rw[e.neutral hr]
  ring
 have dh (t:ℝ):HD γ (s.x t*s.G t*s.W t-s.B t*s.D m b t) t:=by
  apply((e.dG t).mul (e.dD t)).congr_deriv
  rw[e.neutral hr]
  ring
 refine conservative e.hT pf pg ph df dg dh ?_ ?_ ?_ (e.conserved hr)
 ·intro t hz
  refine⟨s.x t*s.G t*s.B t,s.A t^2,
   mulP (mulP (e.posx t) (e.posG t)) (e.posB t),powP (e.posA t) _,?_⟩
  linear_combination-(s.A t*s.B t)*hz
 ·intro t hz
  refine⟨s.A t*s.G t,s.B t^2,mulP (e.posA t) (e.posG t),powP (e.posB t) _,?_⟩
  linear_combination-(s.B t*s.G t)*hz
 ·intro t hz
  refine⟨s.B t*s.A t,s.x t*s.G t^2,mulP (e.posB t) (e.posA t),
   mulP (e.posx t) (powP (e.posG t) _),?_⟩
  linear_combination-(s.A t*s.G t)*hz
lemma oriented {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (hr:ρ=1) (hh:s.h 0<0):
  0<s.A 0*s.W 0∧
   ∀t,0≤s.A t*s.W t∧0≤s.B t*s.C m b t∧0≤s.G t*s.D m b t:=by
 have h:0<s.A 0*s.W 0:=by
  rw[W,e.trough,zero_mul,zero_sub]
  exact mulP (e.posA 0) (neg_pos.mpr (mulPN e.up hh))
 exact⟨h,(e.sign hr).resolve_right (λ z↦h.not_ge (z 0).1)⟩
lemma J_pos {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (hr:ρ=1) (hh:s.h 0<0):0<s.J m b μ 0:=by
 obtain⟨h,hp⟩:=e.oriented hr hh
 have hL:0<s.L m b 0:=
  addPN (addPN h (hp 0).2.1) (hp 0).2.2
 rw[J,e.neutral hr,zero_mul,subZ]
 exact mulP (mulP (by norm_num) (zeroLt.trans e.hm)) hL
lemma kernel {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (hr:ρ=1) (hh:s.h 0=0) (hi:s.i 0=0):s.j 0=0:=by
 have h:s.C m b 0=0:=by simp only[C,U,W,e.trough,hh,hi,mulZ,zero_mul,subZ,addZ]
 have hz:s.D m b 0-(1-b)*s.C m b 0+p b*μ*s.v 0=0:=by
  rcases e.sign hr with pos|neg
  ·have hm:LMin (s.C m b) 0:=Eventually.of_forall λ t↦
    h.trans_le ((mul_nonneg_iff_of_pos_left (e.posB t)).mp (pos t).2.1)
   exact hm.hasDerivAt_eq_zero (e.dC 0)
  ·have hm:LMax (s.C m b) 0:=Eventually.of_forall λ t↦
    leT (leNot (λ hp↦(neg t).2.1.not_gt (mulP (e.posB t) hp))) h.ge
   exact hm.hasDerivAt_eq_zero (e.dC 0)
 simp only[h,D,V,U,W,e.trough,hh,hi,mulZ,zero_mul,subZ,addZ] at hz
 exact(mulEq.mp hz).resolve_left e.up.ne'
lemma xmax {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ):∃K,∀t,s.x t≤K:=by
 have cx:=contIff.mpr λ t↦(e.dx t).continuousAt
 obtain⟨r,_,hm⟩:=ccIcc.exists_isMaxOn
  (nonempty_Icc.mpr (leAddR e.hT.le:(0:ℝ)≤0+s.T)) cx.continuousOn
 refine⟨s.x r,λ t↦?_⟩
 obtain⟨y,hy,he⟩:=e.px.exists_mem_Ioc e.hT t 0
 exact he.trans_le (maxIff.mp hm y ⟨hy.1.le,hy.2⟩)
lemma energy {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (hμ:μ=0) (hh:s.h 0=0) (hi:s.i 0=0) (hj:s.j 0=0)
  {u:ℝ}(hu:0≤u):s.i u=0:=by
 obtain⟨K,hK⟩:=e.xmax
 let R:=λ t↦s.h t^2+s.i t^2+s.j t^2
 let F:=λ t↦2*s.h t*s.i t+2*s.i t*s.j t+
  2*s.j t*(-s.j t-p b*s.i t-s.x t*s.h t)
 have dR (t:ℝ):HD R (F t) t:=by
  apply((((e.dh t).pow 2).add ((e.di t).pow 2)).add ((e.dj t).pow 2)).congr_deriv
  rw[hμ]
  unfold F
  ring
 let k:=2+p b+K
 have bound (t:ℝ):F t≤k*R t:=by
  have hp:0<p b:=mulP e.hb (by linarith only[e.hb'])
  have hx:=e.posx t
  have kp:=hx.trans_le (hK t)
  unfold F k R
  linarith only[sqNN (s.h t-s.i t),sqNN (s.i t-s.j t),
   mulNN hp.le (sqNN (s.i t+s.j t)),
   mulNN hx.le (sqNN (s.h t+s.j t)),
   mulNN (subNN.mpr (hK t)) (addNN (sqNN (s.h t)) (sqNN (s.j t))),
   sqNN (s.h t),sqNN (s.j t),mulNN hp.le (sqNN (s.h t)),
   mulNN kp.le (sqNN (s.i t))]
 have mon:Antitone (λ t↦Real.exp (-k*t)*R t):=by
  apply antitone_of_hasDerivAt_nonpos (f':=λ t↦Real.exp (-k*t)*(F t-k*R t))
  ·intro t
   apply((((dId t).const_mul (-k)).exp).mul (dR t)).congr_deriv
   ring
  ·exact λ t↦mulNP' (expP _).le (sub_nonpos.mpr (bound t))
 have hm:=mon hu
 simp only[R,hh,hi,hj,zero_pow (by decide:2≠0),zeroAdd,mulZ] at hm
 by_contra hn
 exact hm.not_gt (mulP (expP _) (addPN
  (add_pos_of_nonneg_of_pos (sqNN _) (sqPos hn)) (sqNN _)))
lemma injective {m b ρ μ:ℝ}{s:Smpl}(e:s.Eqs m b ρ μ) (hr:ρ=1) (hh:s.h 0=0) (hi:s.i 0=0):
  s.j 0=0∧s.shift=0∧μ=0:=by
 have hj:=e.kernel hr hh hi
 have hμ:=e.neutral hr
 have ht:=e.energy hμ hh hi hj e.hT.le
 have hf:=e.ei 0
 rw[zeroAdd,ht,hi,zeroAdd] at hf
 exact⟨hj,(mulEq.mp hf.symm).resolve_right e.up.ne',hμ⟩
end Eqs
end Smpl
structure Chart (b:ℝ) (M R:ℝ→ℝ) where
 dm:ℝ→ℝ
 samples:ℝ→Smpl
 hM:∀ᶠ t in 𝓝 (0:ℝ),HD M (dm t) t
 eqs:∀ᶠ t in 𝓝 (0:ℝ),(samples t).Eqs (M t) b (R t) (dm t)
 neutral:R 0=1
 orient:(samples 0).h 0<0
 cm:CtAt dm 0
 cx:CtAt (λ t↦(samples t).x 0) 0
 cv:CtAt (λ t↦(samples t).v 0) 0
 ca:CtAt (λ t↦(samples t).a 0) 0
 cA:CtAt (λ t↦(samples t).A 0) 0
 cB:CtAt (λ t↦(samples t).B 0) 0
 cG:CtAt (λ t↦(samples t).G 0) 0
 ch:CtAt (λ t↦(samples t).h 0) 0
 ci:CtAt (λ t↦(samples t).i 0) 0
 cj:CtAt (λ t↦(samples t).j 0) 0
namespace Chart
open Smpl
lemma contJ {b:ℝ}{M R:ℝ→ℝ}(data:Chart b M R):CtAt (λ t↦(data.samples t).J (M t) b (data.dm t) 0) 0:=by
 have hm:=data.hM.self_of_nhds.continuousAt
 have cm:=data.cm
 have cx:=data.cx
 have cv:=data.cv
 have ca:=data.ca
 have cA:=data.cA
 have cB:=data.cB
 have cG:=data.cG
 have ch:=data.ch
 have ci:=data.ci
 have cj:=data.cj
 unfold J P L D₀ C₀ D C W₀ U₀ V₀ W U V g
 fun_prop
lemma factor {b:ℝ}{M R:ℝ→ℝ}(data:Chart b M R):∃θ:ℝ→ℝ,∀ᶠ t in 𝓝 (0:ℝ),
  0<θ t∧HD M (θ t*(1-R t)) t:=by
 have h₀:=data.eqs.self_of_nhds.J_pos data.neutral data.orient
 have hp:∀ᶠ t in 𝓝 (0:ℝ),0<(data.samples t).J (M t) b (data.dm t) 0:=
  data.contJ.eventually (ltNhd h₀)
 have h:∀ᶠ t in 𝓝 (0:ℝ),∃a:ℝ,0<a∧HD M (a*(1-R t)) t:=by
  filter_upwards[data.eqs,hp,data.hM] with t e p d
  obtain⟨a,ha,eq⟩:=e.factor_at p
  exact⟨a,ha,d.congr_deriv eq⟩
 classical
 let Q:=λ t a↦0<a∧HD M (a*(1-R t)) t
 refine⟨λ t↦if h:∃a,Q t a then Classical.choose h else 0,?_⟩
 filter_upwards[h] with t ht
 rw[dif_pos ht]
 exact Classical.choose_spec ht
end Chart
end Orient
end
section
namespace Orient
open Set Filter Function Topology Physical
structure AdjF {b:ℝ}{M R:Fn}(d:Fam b M R) where
 A:Surf
 B:Surf
 G:Surf
 hb:b≤1/2
 hm:1<M 0
 hr:R 0=1
 cR:CtAt R 0
 cm:CDAt ℝ 1 M 0
 ck:CDAt ℝ 1 d.scale 0
 sx:∀ᶠ z in 𝓝 (0:ℝ),∀t,CDAt ℝ 2 d.X (z,t)
 sv:∀ᶠ z in 𝓝 (0:ℝ),∀t,CDAt ℝ 2 d.v (z,t)
 sa:∀ᶠ z in 𝓝 (0:ℝ),∀t,CDAt ℝ 2 d.a (z,t)
 px:∀ᶠ z in 𝓝 (0:ℝ),∀t,0<d.X (z,t)
 atTrough:∀ᶠ z in 𝓝 (0:ℝ),d.v (z,0)=0
 up:0<d.a (0,0)
 orient:vary d.X 0<0
 cA:CtAt (λ z↦A (z,0)) 0
 cB:CtAt (λ z↦B (z,0)) 0
 cG:CtAt (λ z↦G (z,0)) 0
 positive:∀ᶠ z in 𝓝 (0:ℝ),∀t,0<A (z,t)∧0<B (z,t)∧0<G (z,t)
 perA:Floquet A d.T (λ z↦(R z)⁻¹)
 perB:Floquet B d.T (λ z↦(R z)⁻¹)
 perG:Floquet G d.T (λ z↦(R z)⁻¹)
 hA:Solves A d.scale (λ y↦A y-p b*d.X y*G y)
 hB:Solves B d.scale (λ y↦(1-b)*B y-A y)
 hG:Solves G d.scale (λ y↦b*G y-B y)
namespace AdjF
def val (F:Surf) (k:Fn) (z t:ℝ):=F (z,t/k z)
def grad (F:Surf) (z t:ℝ):=fderiv ℝ F (z,t) (1,0)
def gradval (F:Surf) (k:Fn) (z t:ℝ):=grad F z (t/k z)
def time (k:Fn) (z t:ℝ):=(t/k z)*deriv k z
private lemma diff {z:ℝ}{F:Surf}(h:∀t,CDAt ℝ 2 F (z,t)) (t:ℝ):
  HD (λ s↦F (s,t)) (grad F z t) z:=
 ((h t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq z
  ((dId z).prodMk (dConst z t)) rfl
private lemma grad_per {z T:ℝ}{F:Surf}(h:∀ᶠ s in 𝓝 z,Per (λ t↦F (s,t)) T)
  (hs:∀t,CDAt ℝ 2 F (z,t)):Per (grad F z) T:=by
 intro t
 apply(diff hs (t+T)).unique
 apply(diff hs t).congr_of_eventuallyEq
 exact h.mono λ _ hp↦hp t
private lemma rescale {f:ℝ→ℝ}{l t r:ℝ}(hl:0<l)
  (h:HD f (l*r) (t/l)):
  HD (λ s↦f (s/l)) r t:=by
 apply(h.comp t ((dId t).div_const l)).congr_deriv
 field_simp
private lemma grad_diff {z:ℝ}{k:Fn}{F Y:Surf}
  (h:∀ᶠ s in 𝓝 z,∀t,HD (λ x↦F (s,x)) (k s*Y (s,t)) t)
  (hs:∀t,CDAt ℝ 2 F (z,t))
  (hk:0<k z) (dk:DiffAt ℝ k z) {t r:ℝ}
  (dY:HD (λ s↦Y (s,t/k z)) r z):
  HD (gradval F k z)
   (r+deriv k z/k z*val Y k z t) t:=by
 let u:=t/k z
 have h0:=hs u
 have ds:DiffAt ℝ (fderiv ℝ F) (z,u):=
  (h0.fderiv_right (m:=1) leR).differentiableAt one_ne_zero
 have dif:∀ᶠ s in 𝓝 z,DiffAt ℝ F (s,u):=by
  have hc':CtAt (λ s:ℝ↦(s,u)) z:=cAtId.prodMk cAtC
  exact(hc'.tendsto.eventually (h0.eventually (by simp))).mono
   λ _ hh↦hh.differentiableAt (by simp)
 have hp:(λ s:ℝ↦fderiv ℝ F (s,u) (0,1))=ᶠ[𝓝 z]
   (λ s↦k s*Y (s,u)):=by
  filter_upwards[dif,h] with s hd ho
  exact(hd.hasFDerivAt.comp_hasDerivAt_of_eq u
   ((dConst u s).prodMk (dId u)) rfl).unique (ho u)
 have x:=ds.hasFDerivAt.comp_hasDerivAt_of_eq z
  ((dId z).prodMk (dConst z u)) rfl
 have y:=ds.hasFDerivAt.comp_hasDerivAt_of_eq u
  ((dConst u z).prodMk (dId u)) rfl
 have hs':=h0.isSymmSndFDerivAt (by simp) (0,1) (1,0)
 have he:=(x.clm_apply (dConst z ((0,1):ℝ×ℝ))).unique
  ((dk.hasDerivAt.mul dY).congr_of_eventuallyEq hp)
 apply rescale (f:=grad F z) hk
 apply(y.clm_apply (dConst u ((1,0):ℝ×ℝ))).congr_deriv
 simp only[map_zero,addZ] at he⊢
 rw[hs',he]
 unfold val
 field_simp
 ring
private lemma dtime (k:Fn) (z t:ℝ):
  HD (time k z) (deriv k z/k z) t:=by
 apply(((dId t).div_const (k z)).mul_const (deriv k z)).congr_deriv
 ring
private lemma per_val {z T:ℝ}{k:Fn}{F:Surf}(h:Per (λ t↦F (z,t)) T) (hk:0<k z):
  Per (val F k z) (k z*T):=by
 intro t
 unfold val
 rw[add_div,mulDivL _ hk.ne']
 exact h _
private lemma per_gradval {z T:ℝ}{k:Fn}{F:Surf}(h:∀ᶠ s in 𝓝 z,Per (λ t↦F (s,t)) T)
  (hs:∀t,CDAt ℝ 2 F (z,t)) (hk:0<k z):
  Per (gradval F k z) (k z*T):=by
 intro t
 unfold gradval
 rw[add_div,mulDivL _ hk.ne']
 exact grad_per h hs _
private lemma per_time {z:ℝ}{k:Fn}(hk:0<k z) (T t:ℝ):
  time k z (t+k z*T)=time k z t+T*deriv k z:=by
 unfold time
 rw[add_div,mulDivL _ hk.ne',add_mul]
private lemma reciprocal {z T:ℝ}{k:Fn}{F:Surf}{r:ℝ}(h:∀t,F (z,t+T)=r⁻¹*F (z,t))
  (hk:0<k z) (t:ℝ):
  val F k z (t+k z*T)=r⁻¹*val F k z t:=by
 unfold val
 rw[add_div,mulDivL _ hk.ne',h]
def sample {b:ℝ}{M R:Fn}{d:Fam b M R}(a:AdjF d) (z:ℝ):Smpl where
 T:=d.scale z*d.T
 shift:=-(d.T*deriv d.scale z)
 x:=λ t↦p b*val d.X d.scale z t
 v:=val d.v d.scale z
 a:=val d.a d.scale z
 A:=val a.A d.scale z
 B:=val a.B d.scale z
 G:=val a.G d.scale z
 h:=λ t↦gradval d.X d.scale z t/val d.X d.scale z t-
  time d.scale z t*val d.v d.scale z t
 i:=λ t↦gradval d.v d.scale z t-time d.scale z t*val d.a d.scale z t
 j:=λ t↦gradval d.a d.scale z t-time d.scale z t*
  acc b (M z) (val d.X d.scale z t) (val d.v d.scale z t) (val d.a d.scale z t)
private structure Slice {b:ℝ}{M R:Fn}(d:Fam b M R) (z:ℝ):Prop where
 hk:0<d.scale z
 dk:DiffAt ℝ d.scale z
 dm:DiffAt ℝ M z
 px:∀t,0<d.X (z,t)
 sx:∀t,CDAt ℝ 2 d.X (z,t)
 sv:∀t,CDAt ℝ 2 d.v (z,t)
 sa:∀t,CDAt ℝ 2 d.a (z,t)
 hx:∀ᶠ s in 𝓝 z,∀t,HD (λ u↦d.X (s,u))
  (d.scale s*(d.v (s,t)*d.X (s,t))) t
 hv:∀ᶠ s in 𝓝 z,∀t,HD (λ u↦d.v (s,u)) (d.scale s*d.a (s,t)) t
 ha:∀ᶠ s in 𝓝 z,∀t,HD (λ u↦d.a (s,u))
  (d.scale s*acc b (M s) (d.X (s,t)) (d.v (s,t)) (d.a (s,t))) t
namespace Slice
private lemma dx {b z:ℝ}{M R:Fn}{d:Fam b M R}(s:Slice d z) (t:ℝ):HD (val d.X d.scale z)
  (val d.v d.scale z t*val d.X d.scale z t) t:=
 rescale s.hk (s.hx.self_of_nhds _)
private lemma dv {b z:ℝ}{M R:Fn}{d:Fam b M R}(s:Slice d z) (t:ℝ):HD (val d.v d.scale z) (val d.a d.scale z t) t:=
 rescale s.hk (s.hv.self_of_nhds _)
private lemma da {b z:ℝ}{M R:Fn}{d:Fam b M R}(s:Slice d z) (t:ℝ):HD (val d.a d.scale z)
  (acc b (M z) (val d.X d.scale z t) (val d.v d.scale z t) (val d.a d.scale z t)) t:=
 rescale s.hk (s.ha.self_of_nhds _)
private lemma dgradX {b z:ℝ}{M R:Fn}{d:Fam b M R}(s:Slice d z) (t:ℝ):HD (gradval d.X d.scale z)
  (gradval d.v d.scale z t*val d.X d.scale z t+
   val d.v d.scale z t*gradval d.X d.scale z t+
   deriv d.scale z/d.scale z*(val d.v d.scale z t*val d.X d.scale z t)) t:=
 grad_diff (Y:=λ y↦d.v y*d.X y) s.hx s.sx s.hk s.dk
  ((diff s.sv _).mul (diff s.sx _))
private lemma dgradv {b z:ℝ}{M R:Fn}{d:Fam b M R}(s:Slice d z) (t:ℝ):HD (gradval d.v d.scale z)
  (gradval d.a d.scale z t+deriv d.scale z/d.scale z*val d.a d.scale z t) t:=
 grad_diff (Y:=d.a) s.hv s.sv s.hk s.dk (diff s.sa _)
private lemma dgrada {b z:ℝ}{M R:Fn}{d:Fam b M R}(s:Slice d z) (t:ℝ):HD (gradval d.a d.scale z)
  (-gradval d.a d.scale z t-p b*gradval d.v d.scale z t-
   p b*gradval d.X d.scale z t+p b*deriv M z+
   deriv d.scale z/d.scale z*
    acc b (M z) (val d.X d.scale z t) (val d.v d.scale z t) (val d.a d.scale z t)) t:=
 grad_diff (Y:=λ y↦acc b (M y.1) (d.X y) (d.v y) (d.a y)) s.ha s.sa s.hk s.dk
  (((((diff s.sa _).neg).sub ((diff s.sv _).const_mul (p b))).sub
   ((diff s.sx _).const_mul (p b))).add (s.dm.hasDerivAt.const_mul (p b)))
private lemma dh {b z:ℝ}{M R:Fn}{d:Fam b M R}(a:AdjF d) (s:Slice d z) (t:ℝ):HD (a.sample z).h ((a.sample z).i t) t:=by
 have h:0<val d.X d.scale z t:=s.px _
 apply(((s.dgradX t).div (s.dx t) h.ne').sub
  ((dtime d.scale z t).mul (s.dv t))).congr_deriv
 simp only[sample]
 field_simp
 ring
private lemma di {b z:ℝ}{M R:Fn}{d:Fam b M R}(a:AdjF d) (s:Slice d z) (t:ℝ):HD (a.sample z).i ((a.sample z).j t) t:=by
 apply((s.dgradv t).sub ((dtime d.scale z t).mul (s.da t))).congr_deriv
 simp only[sample]
 ring
private lemma dj {b z:ℝ}{M R:Fn}{d:Fam b M R}(a:AdjF d) (s:Slice d z) (t:ℝ):HD (a.sample z).j
  (Smpl.p b*deriv M z-(a.sample z).j t-Smpl.p b*(a.sample z).i t-
   (a.sample z).x t*(a.sample z).h t) t:=by
 have h:0<val d.X d.scale z t:=s.px _
 have dg:=((((s.da t).neg.sub ((s.dv t).const_mul (p b))).sub
  ((s.dx t).const_mul (p b))).add_const (p b*M z))
 apply((s.dgrada t).sub ((dtime d.scale z t).mul dg)).congr_deriv
 simp only[sample,Pi.sub_apply,Pi.neg_apply,acc,Smpl.p,p]
 field_simp
 ring
end Slice
private lemma near_diff {k:Fn}(h:CDAt ℝ 1 k 0):
  ∀ᶠ s in 𝓝 (0:ℝ),DiffAt ℝ k s:=
 (h.eventually (by simp)).mono λ _ d'↦d'.differentiableAt one_ne_zero
private lemma near {b:ℝ}{M R:Fn}{d:Fam b M R}(a:AdjF d):∀ᶠ z in 𝓝 (0:ℝ),Slice d z:=by
 have hp:0<d.scale 0:=d.unit.symm▸zeroLt
 filter_upwards[a.ck.continuousAt.eventually (ltNhd hp),near_diff a.ck,near_diff a.cm,
  a.px,a.sx,a.sv,a.sa,evEv.mpr d.hX,
  evEv.mpr d.hv,evEv.mpr d.ha]
  with z hk dk dm px sx sv sa hx hv ha
 exact⟨hk,dk,dm,px,sx,sv,sa,hx,hv,ha⟩
lemma equations {b:ℝ}{M R:Fn}{d:Fam b M R}(a:AdjF d):
  ∀ᶠ z in 𝓝 (0:ℝ),(a.sample z).Eqs (M z) b (R z) (deriv M z):=by
 have hr:0<R 0:=a.hr.symm▸zeroLt
 have hu:=(d.sa.diff 0).continuousAt.eventually (ltNhd a.up)
 filter_upwards[a.near,a.cm.continuousAt.eventually (ltNhd a.hm),
  a.cR.eventually (ltNhd hr),a.atTrough,hu,a.positive,
  evEv.mpr d.perX,evEv.mpr d.perv,
  evEv.mpr d.pera,a.perA,a.perB,a.perG,a.hA,a.hB,a.hG]
  with z s hm hr' tr up pos px pv pa pA pB pG dA dB dG
 have hp:0<p b:=mulP d.hb (subP.mpr d.hb')
 have xp:=per_val px.self_of_nhds s.hk
 have vp:=per_val pv.self_of_nhds s.hk
 have ap:=per_val pa.self_of_nhds s.hk
 have xgp:=per_gradval px s.sx s.hk
 have vgp:=per_gradval pv s.sv s.hk
 have agp:=per_gradval pa s.sa s.hk
 refine⟨d.hb,a.hb,hm,hr',mulP s.hk d.posT,?_,?_,λ t↦mulP hp (s.px _),
  λ t↦(pos _).1,λ t↦(pos _).2.1,λ t↦(pos _).2.2,?_,vp,ap,
  reciprocal pA s.hk,reciprocal pB s.hk,reciprocal pG s.hk,?_,?_,?_,?_,s.dv,s.da,
  ?_,?_,?_,s.dh a,s.di a,s.dj a⟩
 ·simpa only[sample,val,zeroDiv] using tr
 ·simpa only[sample,val,zeroDiv] using up
 ·intro t
  simp only[sample,xp t]
 ·intro t
  simp only[sample,xgp t,xp t,vp t,per_time s.hk]
  ring
 ·intro t
  simp only[sample,vgp t,ap t,per_time s.hk]
  ring
 ·intro t
  simp only[sample,agp t,ap t,xp t,vp t,per_time s.hk,Smpl.g,acc,p,Smpl.p]
  ring
 ·intro t
  apply((s.dx t).const_mul (p b)).congr_deriv
  simp only[sample]
  ring
 ·intro t
  exact rescale s.hk (dA (t/d.scale z))
 ·intro t
  exact rescale s.hk (dB (t/d.scale z))
 ·intro t
  exact rescale s.hk (dG (t/d.scale z))
private lemma cg {F:Surf}(h:Smooth F):CtAt (λ z↦grad F z 0) 0:=by
 have c:CtAt (λ z:ℝ↦(z,(0:ℝ))) 0:=
  cAtId.prodMk cAtC
 exact(((h 0).continuousAt_fderiv (by simp)).comp_of_eq c rfl).clm_apply
  (g:=λ _↦((1,0):ℝ×ℝ)) cAtC
def chart {b:ℝ}{M R:Fn}{d:Fam b M R}(a:AdjF d):Chart b M R where
 dm:=deriv M
 samples:=a.sample
 hM:=(near_diff a.cm).mono λ _ h↦h.hasDerivAt
 eqs:=a.equations
 neutral:=a.hr
 orient:=by
  simpa only[sample,val,gradval,time,zeroDiv,zero_mul,subZ,grad,vary]
   using divNeg a.orient (d.pos 0).1
 cm:=(a.cm.continuousAt_fderiv one_ne_zero).clm_apply cAtC
 cx:=by simpa only[sample,val,zeroDiv] using(d.sX.diff 0).continuousAt.const_mul (p b)
 cv:=by simpa only[sample,val,zeroDiv] using(d.sv.diff 0).continuousAt
 ca:=by simpa only[sample,val,zeroDiv] using(d.sa.diff 0).continuousAt
 cA:=by simpa only[sample,val,zeroDiv] using a.cA
 cB:=by simpa only[sample,val,zeroDiv] using a.cB
 cG:=by simpa only[sample,val,zeroDiv] using a.cG
 ch:=by
  simp only[sample,val,gradval,time,zeroDiv,zero_mul,subZ]
  exact(cg d.sX).div (d.sX.diff 0).continuousAt (d.pos 0).1.ne'
 ci:=by simpa only[sample,gradval,time,zeroDiv,zero_mul,subZ] using cg d.sv
 cj:=by simpa only[sample,gradval,time,zeroDiv,zero_mul,subZ] using cg d.sa
lemma factor {b:ℝ}{M R:Fn}{d:Fam b M R}(a:AdjF d):∃θ:ℝ→ℝ,∀ᶠ t in 𝓝 (0:ℝ),
  0<θ t∧HD M (θ t*(1-R t)) t:=a.chart.factor
end AdjF
end Orient
end
section
namespace Continuation
open Set Function Filter Topology Orient
open scoped ContDiff
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/385f48c79da9941970640ee8a9b8c921094c8423/proofs/mo-503733.lean#L896-L908 (via LTS Wiki)
lemma contDiffAt_eventually_right_inv {F:Type*}[NACG F] [NSp ℝ F]
  [CompleteSpace F] {f:F→F}{f':F ≃L[ℝ] F}{a:F}
  (hf:CDAt ℝ (↑(⊤:ℕ∞)) f a) (hf':HFD f (f':F→L[ℝ] F) a):
  (∀ᶠ y in 𝓝 (f a),f (hf.localInverse hf' (by simp) y)=y)∧
  (∀s∈𝓝 a,f '' s∈𝓝 (f a)):=by
 have hne:(↑(⊤:ℕ∞):ℕ∞ω)≠0:=by simp
 let e:=hf.toOpenPartialHomeomorph f hf' hne
 have ha:a∈e.source:=hf.mem_toOpenPartialHomeomorph_source hf' hne
 have hfa:f a∈e.target:=e.map_source ha
 refine⟨?_,λ s hs↦?_⟩
 ·filter_upwards[e.open_target.mem_nhds hfa] with y hy
  exact e.right_inv hy
 ·exact e.image_mem_nhds ha hs
namespace Shot
end Shot
end Continuation
end
section
namespace Cone
open Set Filter Topology Function
def Z (b m:ℝ) (v a:Fn) (t:ℝ):=m-v t-a t/b
private def weight (K:ℝ) (f:Fn) (t:ℝ):=Real.exp (K*t)*f t
private lemma min_right {T:ℝ}{f:Fn}{t d:ℝ}(h:IsMinOn f (Icc 0 T) t)
  (ht:t∈Icc 0 T) (ht':t<T) (hd:HD f d t):0≤d:=by
 apply ge_of_tendsto hd.tendsto_slope_zero_right
 filter_upwards[selfNhd,subNhd
  (gtNhd (subP.mpr ht'))] with r hr hrt
 change 0< r at hr
 change r<T-t at hrt
 simp only[smEq]
 exact mulNN (inv_pos.mpr hr).le (subNN.mpr
  (minIff.mp h (t+r) ⟨addNN ht.1 hr.le,by linarith only[hrt]⟩))
private lemma minimum {T:ℝ}{f:Fn}(hf:Cts f) (hT:0<T) (K:ℝ):
  ∃t∈Icc 0 T,IsMinOn (weight K f) (Icc 0 T) t:=by
 have hc:Cts (weight K f):=(cConst.mul cId).rexp.mul hf
 exact ccIcc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc.continuousOn
private lemma lower {T:ℝ}{K:ℝ}{f g A B:Fn}{t s:ℝ}
  (df:∀x,HD f (A x*f x-B x*g x) x)
  (hB:∀x,0≤B x) (hK:∀x∈Icc 0 T,B x<K+A x)
  (pos:0≤f T) (ht:t∈Icc 0 T)
  (hmin:IsMinOn (weight K f) (Icc 0 T) t)
  (hmin':IsMinOn (weight K g) (Icc 0 T) s)
  (hn:weight K f t<0):weight K g s<weight K f t:=by
 have ht':t<T:=ht.2.lt_of_ne λ e↦by
  rw[e] at hn
  exact hn.not_ge (mulNN (expP _).le pos)
 have der:HD (weight K f)
   ((K+A t)*weight K f t-B t*weight K g t) t:=by
  apply(((((dId t).const_mul K).exp)).mul (df t)).congr_deriv
  simp only[weight]
  ring
 have nn:=min_right hmin ht ht' der
 by_contra! bad
 have he:=mulLeL (bad.trans (minIff.mp hmin' t ht)) (hB t)
 exact(mul_lt_mul_of_neg_right (hK t ht) hn).not_ge
  (he.trans (subNN.mp nn))
lemma interval {T b:ℝ}{P Q R A B:Fn}
  (hT:0<T) (hb:0<b) (hb':b<1)
  (hP:0≤P T) (hQ:0≤Q T) (hR:0≤R T)
  (cA:Cts A) (cB:Cts B) (posB:∀t,0≤B t)
  (dP:∀t,HD P (A t*P t-B t*R t) t)
  (dQ:∀t,HD Q ((b-1)*Q t-(1-b)*P t) t)
  (dR:∀t,HD R (-b*R t-b*Q t) t):
  ∀t∈Icc 0 T,0≤P t∧0≤Q t∧0≤R t:=by
 obtain⟨t,_,hm⟩:=ccIcc.exists_isMaxOn
  (Set.nonempty_Icc.mpr hT.le) (cB.sub cA).continuousOn
 let K:=max 3 (B t-A t+1)
 have hK:∀x∈Icc 0 T,B x<K+A x:=by
  intro x hx
  have h1:B x-A x≤B t-A t:=maxIff.mp hm x hx
  have h2:B t-A t+1≤K:=leMaxR _ _
  linarith only[h1,h2]
 have hk:3≤K:=leMaxL _ _
 have cP:Cts P:=contIff.mpr λ x↦(dP x).continuousAt
 have cQ:Cts Q:=contIff.mpr λ x↦(dQ x).continuousAt
 have cR:Cts R:=contIff.mpr λ x↦(dR x).continuousAt
 obtain⟨x,hx,mx⟩:=minimum cP hT K
 obtain⟨y,hy,my⟩:=minimum cQ hT K
 obtain⟨z,hz,mz⟩:=minimum cR hT K
 have lp:=lower dP posB hK hP hx mx mz
 have lq:=lower (A:=λ _↦b-1) (B:=λ _↦1-b) dQ
  (λ _↦(subP.mpr hb').le) (λ _ _↦by linarith only[hb,hk])
  hQ hy my mx
 have lr:=lower (A:=λ _↦-b) (B:=λ _↦b) dR
  (λ _↦hb.le) (λ _ _↦by linarith only[hb',hk])
  hR hz mz my
 have nx:0≤weight K P x:=by
  by_contra! hn
  have zlt:=lp hn
  have ylt:=lr (zlt.trans hn)
  have xlt:=lq (ylt.trans (zlt.trans hn))
  exact(xlt.trans ylt).not_ge zlt.le
 have ny:0≤weight K Q y:=leNot (λ h↦nx.not_gt ((lq h).trans h))
 have nz:0≤weight K R z:=leNot (λ h↦ny.not_gt ((lr h).trans h))
 intro t ht
 have nn {f:Fn}{u:ℝ}(hu:0≤weight K f u)
   (h:IsMinOn (weight K f) (Icc 0 T) u):0≤f t:=
  nnMulR (hu.trans (minIff.mp h t ht)) (expP _)
 exact⟨nn nx mx,nn ny my,nn nz mz⟩
private lemma preserve {T b:ℝ}{P Q R A B:Fn}
  (hT:0<T) (hb:0<b) (hb':b<1)
  (pP:Per P T) (pQ:Per Q T) (pR:Per R T)
  (hP:0≤P 0) (hQ:0≤Q 0) (hR:0≤R 0)
  (cA:Cts A) (cB:Cts B) (posB:∀t,0≤B t)
  (dP:∀t,HD P (A t*P t-B t*R t) t)
  (dQ:∀t,HD Q ((b-1)*Q t-(1-b)*P t) t)
  (dR:∀t,HD R (-b*R t-b*Q t) t):
  (∀t,0≤P t)∧(∀t,0≤Q t)∧(∀t,0≤R t):=by
 have atT {f:Fn}(p:Per f T) (h:0≤f 0):0≤f T:=by
  have e:f T=f 0:=by simpa using p 0
  exact h.trans_eq e.symm
 have h:=interval hT hb hb' (atT pP hP) (atT pQ hQ) (atT pR hR) cA cB posB dP dQ dR
 have nn {f:Fn}(p:Per f T) (hf:∀t∈Icc 0 T,0≤f t) (x:ℝ):0≤f x:=by
  obtain⟨y,hy,he⟩:=p.exists_mem_Ioc hT x 0
  rw[he]
  exact hf y ⟨hy.1.le,by simpa using hy.2⟩
 exact⟨nn pP (λ t ht↦(h t ht).1),nn pQ (λ t ht↦(h t ht).2.1),
  nn pR (λ t ht↦(h t ht).2.2)⟩
private lemma vanishes {T:ℝ}{f g:Fn}(hT:0<T) (pf:Per f T)
  (df:∀t,HD f (g t) t) (hg:∀t,g t≤0) (t:ℝ):g t=0:=by
 have dec:=antitone_of_hasDerivAt_nonpos df hg
 have mn:LMin f t:=by
  apply Eventually.of_forall
  intro y
  obtain⟨z,hz,he⟩:=pf.exists_mem_Ioc hT y (t-T)
  have ht:z≤t:=by simpa using hz.2
  exact(dec ht).trans_eq he.symm
 exact mn.hasDerivAt_eq_zero (df t)
private lemma force {T b:ℝ}{P Q R A B:Fn}
  (hT:0<T) (hb:0<b) (hb':b<1)
  (pP:Per P T) (pQ:Per Q T) (pR:Per R T)
  (hP:0≤P 0) (hQ:0≤Q 0) (hR:0≤R 0)
  (cA:Cts A) (cB:Cts B) (posB:∀t,0≤B t)
  (dP:∀t,HD P (A t*P t-B t*R t) t)
  (dQ:∀t,HD Q ((b-1)*Q t-(1-b)*P t) t)
  (dR:∀t,HD R (-b*R t-b*Q t) t) (t:ℝ):
  P t=0∧Q t=0∧R t=0:=by
 obtain⟨p,q,r⟩:=preserve hT hb hb' pP pQ pR hP hQ hR cA cB posB dP dQ dR
 have eq:=vanishes hT pQ dQ (λ x↦sub_nonpos.mpr
  ((mulNP (sub_nonpos.mpr hb'.le) (q x)).trans
   (mulNN (subNN.mpr hb'.le) (p x)))) t
 have er:=vanishes hT pR dR (λ x↦sub_nonpos.mpr
  ((mulNP (neg_nonpos.mpr hb.le) (r x)).trans
   (mulNN hb.le (q x)))) t
 have eq':(1-b)*(P t+Q t)=0:=by linear_combination-eq
 have er':b*(R t+Q t)=0:=by linear_combination-er
 have pq:=(mulEq.mp eq').resolve_left (subP.mpr hb').ne'
 have rq:=(mulEq.mp er').resolve_left hb.ne'
 exact⟨by linarith only[pq,q t,p t],by linarith only[pq,q t,p t],
  by linarith only[rq,r t,q t]⟩
private structure Solution (b m T:ℝ) (X v z:Fn):Prop where
 x:∀t,0<X t
 pX:Per X T
 pv:Per v T
 pz:Per z T
 dX:∀t,HD X (v t*X t) t
 dv:∀t,HD v (b*(m-v t-z t)) t
 dz:∀t,HD z ((1-b)*(X t-z t)) t
private lemma compare_sol {T b m:ℝ}{X₁ v₁ z₁ X₂ v₂ z₂:Fn}
  (hT:0<T) (hb:0<b) (hb':b<1)
  (d:Solution b m T X₁ v₁ z₁) (e:Solution b m T X₂ v₂ z₂)
  (hx:X₁ 0≤X₂ 0) (hv:v₂ 0≤v₁ 0) (hz:z₂ 0≤z₁ 0)
  (t:ℝ):X₁ t=X₂ t∧v₁ t=v₂ t∧z₁ t=z₂ t:=by
 let P:=X₂-X₁
 let Q:=z₁-z₂
 let R:=v₁-v₂
 have dP (x:ℝ):HD P (v₂ x*P x-X₁ x*R x) x:=by
  apply((e.dX x).sub (d.dX x)).congr_deriv
  simp only[P,R,Pi.sub_apply]
  ring
 have dQ (x:ℝ):HD Q ((b-1)*Q x-(1-b)*P x) x:=by
  apply((d.dz x).sub (e.dz x)).congr_deriv
  simp only[P,Q,Pi.sub_apply]
  ring
 have dR (x:ℝ):HD R (-b*R x-b*Q x) x:=by
  apply((d.dv x).sub (e.dv x)).congr_deriv
  simp only[Q,R,Pi.sub_apply]
  ring
 obtain⟨p,q,r⟩:=force hT hb hb' (e.pX.sub d.pX) (d.pz.sub e.pz) (d.pv.sub e.pv)
  (subNN.mpr hx) (subNN.mpr hz) (subNN.mpr hv)
  (contIff.mpr λ x↦(e.dv x).continuousAt)
  (contIff.mpr λ x↦(d.dX x).continuousAt)
  (λ x↦(d.x x).le) dP dQ dR t
 exact⟨(subEq.mp p).symm,subEq.mp r,subEq.mp q⟩
private lemma solution {X v a:Fn}{T b m:ℝ}(hb:0<b) (c:SC m b b 1 (1-b) X v a)
  (pp:∀t,X (t+T)=X t∧v (t+T)=v t∧a (t+T)=a t):
  Solution b m T X v (Z b m v a) where
 x:=λ t↦(c.1 t).1
 pX:=λ t↦(pp t).1
 pv:=λ t↦(pp t).2.1
 pz:=by intro t; rw[Z,Z,(pp t).2.1,(pp t).2.2]
 dX:=λ t↦(c.2.1 t).1
 dv:=by
  intro t
  apply(c.2.1 t).2.1.congr_deriv
  unfold Z
  field_simp
  ring
 dz:=by
  intro t
  apply(((c.2.1 t).2.1.const_sub m).sub ((c.2.1 t).2.2.div_const b)).congr_deriv
  unfold Z
  field_simp
  ring
private lemma shift {X v:Fn}{T b m:ℝ}{z:Fn}(d:Solution b m T X v z) (s:ℝ):
  Solution b m T (λ t↦X (s+t)) (λ t↦v (s+t)) (λ t↦z (s+t)) where
 x:=λ t↦d.x (s+t)
 pX:=by intro t; simp only[←add_assoc,d.pX (s+t)]
 pv:=by intro t; simp only[←add_assoc,d.pv (s+t)]
 pz:=by intro t; simp only[←add_assoc,d.pz (s+t)]
 dX:=by
  intro t
  apply((d.dX (s+t)).comp t ((dId t).const_add s)).congr_deriv
  exact mul_one _
 dv:=by
  intro t
  apply((d.dv (s+t)).comp t ((dId t).const_add s)).congr_deriv
  exact mul_one _
 dz:=by
  intro t
  apply((d.dz (s+t)).comp t ((dId t).const_add s)).congr_deriv
  exact mul_one _
lemma phases {X v a:Fn}{b m:ℝ}(hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a) {s t:ℝ}(hx:X s≤X t)
  (hv:v t≤v s) (hz:Z b m v a t≤Z b m v a s):
  ∀r,X (s+r)=X (t+r)∧v (s+r)=v (t+r)∧a (s+r)=a (t+r):=by
 obtain⟨T,hT,pp⟩:=c.2.2.1
 have d:=solution hb c pp
 intro r
 obtain⟨x,y,z⟩:=compare_sol hT hb hb' (shift d s) (shift d t)
  (by simpa using hx) (by simpa using hv) (by simpa using hz) r
 refine⟨x,y,?_⟩
 unfold Z at z
 have h:a (s+r)/b=a (t+r)/b:=by linarith only[z,y]
 field_simp at h
 exact h
lemma projection {X v a:Fn}{b m:ℝ}(hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a) {s t:ℝ}(hx:X s=X t)
  (hv:v t=v s):
  ∀r,X (s+r)=X (t+r)∧v (s+r)=v (t+r)∧a (s+r)=a (t+r):=by
 rcases le_total (Z b m v a t) (Z b m v a s) with h|h
 ·exact phases hb hb' c hx.le hv.le h
 ·intro r
  obtain⟨x,y,z⟩:=phases hb hb' c hx.ge hv.ge h r
  exact⟨x.symm,y.symm,z.symm⟩
private lemma equilibrium {T b m:ℝ}(hm:1<m):
  Solution b m T (λ _↦m) (λ _↦0) (λ _↦m) where
 x:=λ _↦zeroLt.trans hm
 pX:=λ _↦rfl
 pv:=λ _↦rfl
 pz:=λ _↦rfl
 dX:=by intro t; simpa using dConst t m
 dv:=by intro t; simpa using dConst t (0:ℝ)
 dz:=by intro t; simpa using dConst t m
lemma excludes {X v a:Fn}{b m:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a) (s:ℝ):
  ¬ ((X s≤m∧0≤v s∧m≤Z b m v a s)∨(m≤X s∧v s≤0∧Z b m v a s≤m)):=by
 obtain⟨T,hT,pp⟩:=c.2.2.1
 have d:=shift (solution hb c pp) s
 have hn (h:∀r,X (s+r)=m∧v (s+r)=0∧Z b m v a (s+r)=m):False:=by
  have e (t:ℝ):X t=m∧v t=0∧a t=0:=by
   have ht:=h (t-s)
   rw[show s+(t-s)=t by ring] at ht
   obtain⟨x,y,z⟩:=ht
   refine⟨x,y,?_⟩
   unfold Z at z
   have hd:a t/b=0:=by linarith only[z,y]
   exact(div_eq_zero_iff.mp hd).resolve_right hb.ne'
  obtain⟨i,j,ne⟩:=c.2.2.2
  simp only[(e i).1,(e j).1,(e i).2.1,(e j).2.1,(e i).2.2,(e j).2.2,
   ne_eq,not_true_eq_false,or_self] at ne
 rintro (⟨hx,hv,hz⟩|⟨hx,hv,hz⟩)
 ·exact hn (compare_sol hT hb hb' d (equilibrium hm) (by simpa using hx)
   (by simpa using hv) (by simpa using hz))
 ·apply hn
  intro r
  obtain⟨x,y,z⟩:=compare_sol hT hb hb' (equilibrium hm) d (by simpa using hx)
   (by simpa using hv) (by simpa using hz) r
  exact⟨x.symm,y.symm,z.symm⟩
lemma crest {X v a:Fn}{b m:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a) {s:ℝ}(hv:v s=0):
  (X s<m∧0<a s)∨(m<X s∧a s<0):=by
 have h:=excludes hm hb hb' c s
 have pos (hx:X s≤m):0<a s:=by
  by_contra! ha
  have hz:m≤Z b m v a s:=by
   rw[Z,hv,subZ]
   linarith only[divNP ha hb.le]
  exact h (.inl ⟨hx,hv.ge,hz⟩)
 have neg (hx:m≤X s):a s<0:=by
  by_contra! ha
  have hz:Z b m v a s≤m:=by
   rw[Z,hv,subZ]
   exact subLe _ (div_nonneg ha hb.le)
  exact h (.inr ⟨hx,hv.le,hz⟩)
 rcases ltTri (X s) m with h|h|h
 ·exact .inl ⟨h,pos h.le⟩
 ·exact((pos h.le).not_ge (neg h.ge).le).elim
 ·exact .inr ⟨h,neg h.le⟩
end Cone
end
section
namespace Phase
open Set Function Widen Bridge MeasureTheory
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/385f48c79da9941970640ee8a9b8c921094c8423/proofs/arxiv-2604.18903.lean#L10-L21 (via LTS Wiki)
lemma extrema {f v:ℝ→ℝ}{T:ℝ}(h:Per f T) (hT:0<T)
  (hd:∀t,HD f (v t) t):
  ∃a b,v a=0∧v b=0∧∀t,f a≤f t∧f t≤f b:=by
 have hc:Cts f:=contIff.2 λ t↦(hd t).continuousAt
 have hh:Cpct (range f):=by rw[←h.image_Icc hT 0]; exact ccIcc.image hc
 obtain⟨_,⟨a,rfl⟩,ha⟩:=hh.exists_isMinOn (range_nonempty _) cId.continuousOn
 obtain⟨_,⟨b,rfl⟩,hb⟩:=hh.exists_isMaxOn (range_nonempty _) cId.continuousOn
 have hmin:IsMinOn f univ a:=λ t _↦ha (inRng t)
 have hmax:IsMaxOn f univ b:=λ t _↦hb (inRng t)
 exact⟨a,b,(hd a).deriv.symm.trans (hmin.isLocalMin (by simp)).deriv_eq_zero,
  (hd b).deriv.symm.trans (hmax.isLocalMax (by simp)).deriv_eq_zero,
  λ t↦⟨hmin (mem_univ t),hmax (mem_univ t)⟩⟩
def Two (v:Fn) (T:ℝ):Prop:=
 ∃l r:ℝ,l< r∧r<l+T∧v l=0∧v r=0∧
  (∀t∈Ioo l r,v t≠0)∧(∀t∈Ioo r (l+T),v t≠0)
def move (d:ℝ) (f:Fn):Fn:=λ t↦f (t+d)
lemma mp {T:ℝ}{f:Fn}(h:Per f T) (d:ℝ):
  Per (move d f) T:=by
 intro t
 unfold move
 rw[addRC,h]
lemma md {f g:Fn}(h:∀t,HD f (g t) t) (d t:ℝ):
  HD (move d f) (g (t+d)) t:=by
 apply((h (t+d)).comp t ((dId t).add_const d)).congr_deriv
 exact mul_one _
def shift (o:Orb) (d:ℝ):Orb where
 T:=o.T
 p:=o.p
 x:=move d o.x
 v:=move d o.v
 a:=move d o.a
 q:=move d o.q
 U:=move d o.U
 W:=move d o.W
 posT:=o.posT
 posx t:=o.posx (t+d)
 posW t:=o.posW (t+d)
 perx:=mp o.perx d
 perv:=mp o.perv d
 pera:=mp o.pera d
 perq:=mp o.perq d
 perU:=mp o.perU d
 perW:=mp o.perW d
 trough:=by
  obtain⟨t,ht⟩:=o.trough
  exact⟨t-d,by simpa only[move,subAdd] using ht⟩
 moves:=by
  obtain⟨t,ht⟩:=o.moves
  exact⟨t-d,by simpa only[move,subAdd] using ht⟩
 hx:=md o.hx d
 hv:=md o.hv d
 ha:=md o.ha d
 hq:=md o.hq d
 hU:=md o.hU d
 hW:=md o.hW d
def vary {o:Orb}(z:VarT o) (d:ℝ):VarT (shift o d) where
 yI:=move d z.yI
 vI:=move d z.vI
 aI:=move d z.aI
 qI:=move d z.qI
 UI:=move d z.UI
 rate:=move d z.rate
 perqI:=mp z.perqI d
 perUI:=mp z.perUI d
 orient t:=z.orient (t+d)
 fact t:=z.fact (t+d)
 hqI:=md z.hqI d
 hUI:=md z.hUI d
 orig:=md z.orig d
 prod:=md z.prod d
lemma jet {o:Orb}{z:VarT o}(h:PJet z) (d:ℝ):PJet (vary z d) where
 cy:=mp h.cy d
 cv:=mp h.cv d
 ca:=mp h.ca d
 dy:=md h.dy d
 dv:=md h.dv d
 ce:=h.ce.comp (cId.add cConst)
lemma translate {o:Orb}{z:VarT o}(h:Per z.rate o.T) (d:ℝ):
  (∫ t in (0:ℝ)..o.T,((vary z d).qI t+(shift o d).q t*(vary z d).rate t))=
   ∫ t in (0:ℝ)..o.T,(z.qI t+o.q t*z.rate t):=by
 let f:=λ t↦z.qI t+o.q t*z.rate t
 have per:Per f o.T:=by
  intro t
  simp only[f,z.perqI t,o.perq t,h t]
 change(∫ t in (0:ℝ)..o.T,f (t+d))=_
 rw[intervalIntegral.integral_comp_add_right f d,zeroAdd,add_comm o.T]
 simpa only[zeroAdd] using per.intervalIntegral_add_eq d 0
private lemma place {o:Orb}{l r x y:ℝ}(vl:o.v l=0) (vr:o.v r=0)
  (f:∀t∈Ioo l r,o.v t≠0) (g:∀t∈Ioo r (l+o.T),o.v t≠0)
  (xm:x∈Ioo l r) (ym:y∈Ioo r (l+o.T))
  (dx:o.dq x=0) (dy:o.dq y=0)
  (lev:∀t,o.q x≤o.q t∧o.q t≤o.q y):
  Nonempty (Arcs (shift o x) (y-x)):=by
 obtain⟨xl,xr⟩:=xm
 obtain⟨yr,yl⟩:=ym
 refine⟨⟨l-x,r-x,⟨subN.mpr xl,subP.mpr xr⟩,
  ⟨by linarith,by change y-x<l-x+o.T; linarith⟩,?_,?_,?_,?_,?_,?_,?_⟩⟩
 ·change o.v (l-x+x)=0
  rwa[subAdd]
 ·change o.v (r-x+x)=0
  rwa[subAdd]
 ·intro t ht
  exact f (t+x) ⟨by linarith[ht.1],by linarith[ht.2]⟩
 ·intro t ht
  change t∈Ioo (r-x) (l-x+o.T) at ht
  exact g (t+x) ⟨by linarith[ht.1],by linarith[ht.2]⟩
 ·change o.dq (0+x)=0
  rwa[zeroAdd]
 ·change o.dq (y-x+x)=0
  rwa[subAdd]
 ·intro t
  change o.q (0+x)≤o.q (t+x)∧o.q (t+x)≤o.q (y-x+x)
  rw[zeroAdd,subAdd]
  exact lev (t+x)
private lemma positions (o:Orb) {l r:ℝ}(vl:o.v l=0) (vr:o.v r=0)
  (t:ℝ) (ht:o.dq t=0):
  ∃s,(s∈Ioo l r∨s∈Ioo r (l+o.T))∧o.dq s=0∧o.q s=o.q t:=by
 have per:Per (λ x↦(o.q x,o.dq x)) o.T:=by
  intro x
  simp only[Orb.dq,o.perq x,o.perU x]
 obtain⟨s,hs,he⟩:=per.exists_mem_Ioc o.posT t l
 have hz:o.dq s=0:=(argEq Prod.snd he.symm).trans ht
 have hn:=right_ne_zero_of_mul (o.critical hz).ne'
 have hu:s<l+o.T:=hs.2.lt_of_ne (λ e↦hn (by rw[e,o.perv,vl]))
 refine⟨s,?_,hz,argEq Prod.fst he.symm⟩
 rcases ltTri s r with h|h|h
 ·exact .inl ⟨hs.1,h⟩
 ·exact(hn (h▸vr)).elim
 ·exact .inr ⟨h,hu⟩
lemma choose_phase {o:Orb}(h:Two o.v o.T):
  ∃d mid,Nonempty (Arcs (shift o d) mid):=by
 obtain⟨l,r,_,_,vl,vr,f,g⟩:=h
 obtain⟨i,j,zi,zj,lev⟩:=extrema o.perq o.posT o.hq
 obtain⟨x,hx,dx,ex⟩:=positions o vl vr i zi
 obtain⟨y,hy,dy,ey⟩:=positions o vl vr j zj
 have levels (t:ℝ):o.q x≤o.q t∧o.q t≤o.q y:=by rw[ex,ey]; exact lev t
 have ne:x≠y:=by
  intro e
  obtain⟨u,hu⟩:=o.moving_slope
  have hmin:LMin o.q u:=Filter.Eventually.of_forall λ t↦
   ((levels u).2.trans_eq (argEq o.q e.symm)).trans (levels t).1
  exact hu (hmin.hasDerivAt_eq_zero (o.hq u))
 rcases hx with hx|hx<;>rcases hy with hy|hy
 ·exact(ne (one_turn o f hx hy dx dy)).elim
 ·exact⟨x,y-x,place vl vr f g hx hy dx dy levels⟩
 ·have vn:o.v (l+o.T)=0:=(o.perv l).trans vl
  have gn (t:ℝ) (ht:t∈Ioo (l+o.T) (r+o.T)):o.v t≠0:=by
   have hh:=f (t-o.T) ⟨by linarith[ht.1],by linarith[ht.2]⟩
   rwa[←o.perv (t-o.T),subAdd] at hh
  have yn:y+o.T∈Ioo (l+o.T) (r+o.T):=
   ⟨add_lt_add_left hy.1 _,add_lt_add_left hy.2 _⟩
  have dn:o.dq (y+o.T)=0:=by
   simpa only[Orb.dq,o.perq y,o.perU y] using dy
  exact⟨x,y+o.T-x,place vr vn g gn hx yn dx dn
   (by intro t; rw[o.perq]; exact levels t)⟩
 ·exact(ne (one_turn o g hx hy dx dy)).elim
end Phase
end
section
namespace Cone
open Set Function Filter Topology
def lowerLevels (X v:Fn) (A B:Set ℝ):Set ℝ:=
 {x | ∃s∈A,∃t∈B,X s=x∧X t=x∧v s≤v t}
private lemma closed_lower {X v:Fn}{A B:Set ℝ}(cx:Cts X) (cv:Cts v)
  (ha:Cpct A) (hb:Cpct B):
  IsClosed (lowerLevels X v A B):=by
 let R:={p:ℝ×ℝ | X p.1=X p.2∧v p.1≤v p.2}
 have hr:IsClosed R:=(isClosed_eq (cx.comp cFst) (cx.comp cSnd)).inter
  (closedLe (cv.comp cFst) (cv.comp cSnd))
 have he:lowerLevels X v A B=(λ p:ℝ×ℝ↦X p.1) '' ((A×ˢ B) ∩ R):=by
  ext x
  constructor
  ·rintro⟨s,hs,t,ht,hx,hy,hv⟩
   exact⟨(s,t),⟨⟨hs,ht⟩,hx.trans hy.symm,hv⟩,hx⟩
  ·rintro⟨⟨s,t⟩,⟨⟨hs,ht⟩,hy,hv⟩,hx⟩
   exact⟨s,hs,t,ht,hx,hy.symm.trans hx,hv⟩
 rw[he]
 exact(((ha.prod hb).inter_right hr).image (cx.comp cFst)).isClosed
lemma crossing {X v:Fn}{A B:Set ℝ}{l h:ℝ}
  (cx:Cts X) (cv:Cts v) (ha:Cpct A) (hb:Cpct B)
  (ia:InjOn X A) (ib:InjOn X B) (le:l≤h)
  (sa:Icc l h⊆X '' A) (sb:Icc l h⊆X '' B)
  (ll:l∈lowerLevels X v A B) (lh:h∈lowerLevels X v B A):
  ∃s∈A,∃t∈B,X s=X t∧v s=v t:=by
 have cover:Icc l h⊆lowerLevels X v A B ∪ lowerLevels X v B A:=by
  intro x hmem
  obtain⟨s,hs,hx⟩:=sa hmem
  obtain⟨t,ht,hy⟩:=sb hmem
  rcases le_total (v s) (v t) with hv|hv
  ·exact .inl ⟨s,hs,t,ht,hx,hy,hv⟩
  ·exact .inr ⟨t,ht,s,hs,hy,hx,hv⟩
 obtain⟨x,_,⟨s,hs,t,ht,hx,hy,hv⟩,t',ht',s',hs',hy',hx',hv'⟩:=
  isPreconnected_closed_iff.mp isPreconnected_Icc _ _
   (closed_lower cx cv ha hb) (closed_lower cx cv hb ha) cover
   ⟨l,leftIcc.mpr le,ll⟩ ⟨h,rightIcc.mpr le,lh⟩
 have e₁:=ia hs' hs (hx'.trans hx.symm)
 have e₂:=ib ht' ht (hy'.trans hy.symm)
 rw[e₁,e₂] at hv'
 exact⟨s,hs,t,ht,hx.trans hy.symm,leAnti hv hv'⟩
private lemma next {T:ℝ}{f:Fn}{l d:ℝ}(hf:Cts f)
  (hT:0<T) (pf:Per f T) (hl:f l=0)
  (hd:HD f d l) (hp:0<d):
  ∃y,l<y∧y≤l+T∧f y=0∧∀t∈Ioo l y,0<f t:=by
 have ev:∀ᶠ x in 𝓝[>] (0:ℝ),0<f (l+x):=by
  filter_upwards[hd.tendsto_slope_zero_right.eventually (ltNhd hp),
   selfNhd] with x hx hx'
  change 0<x at hx'
  simp only[smEq,hl,subZ] at hx
  exact posMulR hx (inv_pos.mpr hx').le
 obtain⟨δ,hδ,hs⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp ev
 change 0<δ at hδ
 obtain⟨ε,hε,hε'⟩:=exists_between (lt_min hδ hT)
 have he:=(lt_min_iff.mp hε').1
 have ht:=(lt_min_iff.mp hε').2
 have hc:Cpct (Icc (l+ε) (l+T) ∩ {x | f x=0}):=
  ccIcc.inter_right (isClosed_eq hf cConst)
 obtain⟨y,⟨⟨hy,hy'⟩,hz⟩,hmin⟩:=hc.exists_isMinOn
  ⟨l+T,⟨add_le_add_right ht.le _,leR⟩,(pf l).trans hl⟩ cId.continuousOn
 refine⟨y,(lt_add_of_pos_right l hε).trans_le hy,hy',hz,?_⟩
 intro t h
 rcases h with⟨lt,ty⟩
 by_cases ht:t<l+ε
 ·have hh:0<f (l+(t-l)):=hs ⟨subP.mpr lt,by linarith only[ht,he]⟩
  rwa[show l+(t-l)=t by ring] at hh
 have z:0<f (l+ε):=hs ⟨hε,he⟩
 by_contra! hn
 obtain⟨x,⟨xl,xr⟩,hx⟩:=intermediate_value_Icc' (leNot ht)
  hf.continuousOn (show(0:ℝ)∈Icc (f t) (f (l+ε)) from⟨hn,z.le⟩)
 have yx:y≤x:=minIff.mp hmin x ⟨⟨xl,xr.trans (ty.le.trans hy')⟩,hx⟩
 exact ty.not_ge (yx.trans xr)
private lemma right_end {f:Fn}{l y d:ℝ}(h:l<y)
  (hp:∀t∈Ioo l y,0<f t) (hz:f y=0)
  (hd:HD f d y):d≤0:=by
 apply le_of_tendsto hd.tendsto_slope_zero_left
 filter_upwards[selfNhd,subNhd
  (ltNhd (subN.mpr h))] with r hr hl
 change r<0 at hr
 change l-y< r at hl
 have hpos:=hp (y+r) ⟨by linarith only[hl],by linarith only[hr]⟩
 simp only[smEq,hz,subZ]
 exact mulNP (inv_nonpos.mpr hr.le) hpos.le
private structure Geom (X v a:Fn) (m T:ℝ):Prop where
 pos:∀t,0<X t
 posT:0<T
 pX:Per X T
 pv:Per v T
 dX:∀t,HD X (v t*X t) t
 dv:∀t,HD v (a t) t
 side:∀t,v t=0→(X t<m∧0<a t)∨(m<X t∧a t<0)
 proj:∀s t,X s=X t→v t=v s→∀r,X (s+r)=X (t+r)∧v (s+r)=v (t+r)
private structure Rise (X v:Fn) (m l h:ℝ):Prop where
 lt:l<h
 lo:X l<m
 hi:m<X h
 vl:v l=0
 vh:v h=0
 pos:∀t∈Ioo l h,0<v t
namespace Rise
private lemma nn {X v:Fn}{m l h:ℝ}(r:Rise X v m l h) (x:ℝ) (hx:x∈Icc l h):0≤v x:=by
 rcases hx.1.eq_or_lt with he|hl
 ·rw[←he,r.vl]
 rcases hx.2.eq_or_lt with he|hh
 ·rw[he,r.vh]
 exact(r.pos x ⟨hl,hh⟩).le
private lemma inj {X v a:Fn}{m T l h:ℝ}(r:Rise X v m l h) (g:Geom X v a m T):InjOn X (Icc l h):=by
 have cx:Cts X:=contIff.mpr λ x↦(g.dX x).continuousAt
 apply StrictMonoOn.injOn
 apply strictOnD (cvxIcc _ _) cx.continuousOn
 intro t ht
 rw[intIcc] at ht
 rw[(g.dX t).deriv]
 exact mulP (r.pos t ht) (g.pos t)
end Rise
namespace Geom
private lemma backwards {X v a:Fn}{m T:ℝ}(g:Geom X v a m T):Geom (λ t↦X (-t)) (λ t↦-v (-t))
  (λ t↦a (-t)) m T:=by
 exact{
  pos:=λ t↦g.pos (-t)
  posT:=g.posT
  pX:=by
   intro t
   have h:=g.pX (-(t+T))
   rw[show-(t+T)+T=-t by ring] at h
   exact h.symm
  pv:=by
   intro t
   have h:=g.pv (-(t+T))
   rw[show-(t+T)+T=-t by ring] at h
   exact argEq Neg.neg h.symm
  dX:=by
   intro t
   apply((g.dX (-t)).comp t (dId t).neg).congr_deriv
   ring
  dv:=by
   intro t
   apply((g.dv (-t)).comp t (dId t).neg).neg.congr_deriv
   ring
  side:=λ t h↦g.side (-t) (neg_eq_zero.mp h)
  proj:=by
   intro s t hx hv r
   obtain⟨e₁,e₂⟩:=g.proj (-s) (-t) hx (neg_inj.mp hv) (-r)
   simp only[neg_add]
   exact⟨e₁,argEq Neg.neg e₂⟩
 }
private lemma after {X v a:Fn}{m T:ℝ}(g:Geom X v a m T) {l:ℝ}(vl:v l=0) (lo:X l<m):
  ∃h,h≤l+T∧Rise X v m l h:=by
 have hl:=((g.side l vl).resolve_right λ h↦lo.not_ge h.1.le).2
 have cv:=contIff.mpr λ t↦(g.dv t).continuousAt
 obtain⟨y,ly,hy,vy,hp⟩:=next cv g.posT g.pv vl (g.dv l) hl
 have hn:=right_end ly hp vy (g.dv y)
 have hi:=((g.side y vy).resolve_left λ h↦hn.not_gt h.2).1
 exact⟨y,hy,ly,lo,hi,vl,vy,hp⟩
private lemma before {X v a:Fn}{m T:ℝ}(g:Geom X v a m T) {h:ℝ}(vh:v h=0) (hi:m<X h):
  ∃l,h≤l+T∧Rise X v m l h:=by
 have hh:=((g.side h vh).resolve_left λ z↦hi.not_ge z.1.le).2
 let w:=λ t↦v (-t)
 have dw (t:ℝ):HD w (-a (-t)) t:=by
  apply((g.dv (-t)).comp t (dId t).neg).congr_deriv
  ring
 have pw:Per w T:=by
  intro t
  have ht:=g.pv (-(t+T))
  rw[show-(t+T)+T=-t by ring] at ht
  exact ht.symm
 have cw:=contIff.mpr λ t↦(dw t).continuousAt
 have zw:w (-h)=0:=by simpa only[w,neg_neg] using vh
 have hp:0< -a (- -h):=by rw[neg_neg]; exact neg_pos.mpr hh
 obtain⟨y,hy,yt,vy,hpos⟩:=next cw g.posT pw zw (dw (-h)) hp
 have hn:=right_end hy hpos vy (dw y)
 have lo:=((g.side (-y) vy).resolve_right λ z↦hn.not_gt (neg_pos.mpr z.2)).1
 refine⟨-y,by linarith only[yt],by linarith only[hy],lo,hi,vy,vh,?_⟩
 rintro t ⟨ht,ht'⟩
 have h:=hpos (-t) ⟨neg_lt_neg ht',by linarith only[ht]⟩
 simpa only[w,neg_neg] using h
private lemma touch {X v a:Fn}{m T:ℝ}(g:Geom X v a m T) {l h p q s t:ℝ}(A:Rise X v m l h) (B:Rise X v m p q)
  (hs:s∈Icc l h) (ht:t∈Icc p q)
  (hx:X s=X t) (hv:v s=v t):X l=X p:=by
 rcases hs.1.eq_or_lt with e|ls
 ·subst s
  rcases ht.1.eq_or_lt with e|pt
  ·exact hx.trans (argEq X e.symm)
  rcases ht.2.eq_or_lt with e|tq
  ·exact(A.lo.not_ge (B.hi.le.trans_eq ((argEq X e.symm).trans hx.symm))).elim
  ·exact((B.pos t ⟨pt,tq⟩).ne' (hv.symm.trans A.vl)).elim
 rcases ht.1.eq_or_lt with e|pt
 ·subst t
  rcases hs.2.eq_or_lt with e|sh
  ·exact(B.lo.not_ge (A.hi.le.trans_eq ((argEq X e.symm).trans hx))).elim
  ·exact((A.pos s ⟨ls,sh⟩).ne' (hv.trans B.vl)).elim
 have eq:=g.proj s t hx hv.symm
 rcases ltTri (l-s) (p-t) with e|e|e
 ·have d:=(eq (p-t)).2
  rw[show t+(p-t)=p by ring,B.vl] at d
  have x:=A.pos (s+(p-t)) ⟨by linarith only[e],by linarith only[pt,hs.2]⟩
  exact(x.ne' d).elim
 ·have d:=(eq (l-s)).1
  rwa[show s+(l-s)=l by ring,show t+(l-s)=p by linarith only[e]] at d
 ·have d:=(eq (l-s)).2
  rw[show s+(l-s)=l by ring,A.vl] at d
  have x:=B.pos (t+(l-s)) ⟨by linarith only[e],by linarith only[ls,ht.2]⟩
  exact(x.ne d).elim
private lemma interleave {X v a:Fn}{m T:ℝ}(g:Geom X v a m T) {l h p q:ℝ}(A:Rise X v m l h) (B:Rise X v m p q)
  (lo:X p≤X l) (hi:X q≤X h):X l=X p:=by
 have cx:=contIff.mpr λ t↦(g.dX t).continuousAt
 have cv:=contIff.mpr λ t↦(g.dv t).continuousAt
 have le:=(A.lo.trans B.hi).le
 have sa:Icc (X l) (X q)⊆X '' Icc l h:=
  (Icc_subset_Icc leR hi).trans (ivtIcc A.lt.le cx.continuousOn)
 have sb:Icc (X l) (X q)⊆X '' Icc p q:=
  (Icc_subset_Icc lo leR).trans (ivtIcc B.lt.le cx.continuousOn)
 obtain⟨x,ha,hx⟩:=sa (rightIcc.mpr le)
 obtain⟨y,hb,hy⟩:=sb (leftIcc.mpr le)
 obtain⟨s,hs,t,ht,eq,ev⟩:=crossing cx cv ccIcc ccIcc
  (A.inj g) (B.inj g) le sa sb
  ⟨l,leftIcc.mpr A.lt.le,y,hb,rfl,hy,A.vl.trans_le (B.nn y hb)⟩
  ⟨q,rightIcc.mpr B.lt.le,x,ha,rfl,hx,B.vh.trans_le (A.nn x ha)⟩
 exact g.touch A B hs ht eq ev
private lemma maximum {X v a:Fn}{m T:ℝ}(g:Geom X v a m T) {h:ℝ}(upper:∀t,X t≤X h):v h=0∧m<X h:=by
 have top:LMax X h:=Eventually.of_forall upper
 have vh:=(mulEq.mp (top.hasDerivAt_eq_zero (g.dX h))).resolve_right (g.pos h).ne'
 refine⟨vh,?_⟩
 rcases g.side h vh with⟨lo,_⟩|⟨hi,_⟩
 ·obtain⟨u,_,r⟩:=g.after vh lo
  exact(lo.not_ge (r.hi.le.trans (upper u))).elim
 ·exact hi
private lemma minimum {X v a:Fn}{m T:ℝ}(g:Geom X v a m T) {l:ℝ}(lower:∀t,X l≤X t):v l=0∧X l<m:=by
 have bot:LMin X l:=Eventually.of_forall lower
 have vl:=(mulEq.mp (bot.hasDerivAt_eq_zero (g.dX l))).resolve_right (g.pos l).ne'
 refine⟨vl,?_⟩
 rcases g.side l vl with⟨lo,_⟩|⟨hi,_⟩
 ·exact lo
 ·obtain⟨u,_,r⟩:=g.before vl hi
  exact(hi.not_ge ((lower u).trans r.lo.le)).elim
private lemma rising_max {X v a:Fn}{m T:ℝ}(g:Geom X v a m T) {h:ℝ}(upper:∀t,X t≤X h):
  ∃l,h<l+T∧Rise X v m l h∧∀t,X l≤X t:=by
 obtain⟨vh,hi⟩:=g.maximum upper
 obtain⟨l,hl,A⟩:=g.before vh hi
 obtain⟨p,_,_,_,bounds⟩:=Phase.extrema g.pX g.posT g.dX
 have lower (t:ℝ):X p≤X t:=(bounds t).1
 obtain⟨vp,lo⟩:=g.minimum lower
 obtain⟨q,_,B⟩:=g.after vp lo
 have eq:=g.interleave A B (lower l) (upper q)
 have ne:h≠l+T:=by
  intro e
  exact(A.lo.trans hi).ne ((g.pX l).symm.trans (argEq X e.symm))
 exact⟨l,hl.lt_of_ne ne,A,λ t↦eq.trans_le (lower t)⟩
private lemma around {X v a:Fn}{m T:ℝ}(g:Geom X v a m T) {h:ℝ}(upper:∀t,X t≤X h):
  ∃l r,l<h∧h< r∧h<l+T∧r≤l+T∧
   v l=0∧v h=0∧v r=0∧X l=X r∧
   (∀t∈Ioo l h,0<v t)∧(∀t∈Ioo h r,v t<0):=by
 obtain⟨l,hT,A,lo⟩:=g.rising_max upper
 have high:∀t,X (-t)≤X (- -h):=by intro t; rw[neg_neg]; exact upper (-t)
 obtain⟨k,_,B,low⟩:=g.backwards.rising_max (h:=-h) high
 have kl:X (-k)≤X l:=by simpa only[neg_neg] using low (-l)
 have hneg (t:ℝ) (ht:t∈Ioo h (-k)):v t<0:=by
  have hp:=B.pos (-t) ⟨by linarith only[ht.2],neg_lt_neg ht.1⟩
  simpa only[neg_neg,neg_pos] using hp
 have le:-k≤l+T:=by
  by_contra! hn
  exact(hneg (l+T) ⟨hT,hn⟩).ne ((g.pv l).trans A.vl)
 exact⟨l,-k,A.lt,by linarith only[B.lt],hT,le,A.vl,A.vh,neg_eq_zero.mp B.vl,
  leAnti (lo (-k)) kl,A.pos,hneg⟩
end Geom
private lemma geometry {X v a:Fn}{b m T:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a) (hT:0<T)
  (per:∀t,X (t+T)=X t∧v (t+T)=v t∧a (t+T)=a t):
  Geom X v a m T:=by
 refine⟨λ t↦(c.1 t).1,hT,λ t↦(per t).1,λ t↦(per t).2.1,
  λ t↦(c.2.1 t).1,λ t↦(c.2.1 t).2.1,λ _↦crest hm hb hb' c,?_⟩
 intro s t hx hv r
 obtain⟨h,k,_⟩:=projection hb hb' c hx hv r
 exact⟨h,k⟩
lemma two_from_max {X v a:Fn}{b m T:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a) (hT:0<T)
  (per:∀t,X (t+T)=X t∧v (t+T)=v t∧a (t+T)=a t)
  (least:∀s:ℝ,0<s→
   (∀t,X (t+s)=X t∧v (t+s)=v t∧a (t+s)=a t)→T≤s)
  {h:ℝ}(upper:∀t,X t≤X h):
  ∃l,l<h∧h<l+T∧v l=0∧v h=0∧
   (∀t∈Ioo l h,0<v t)∧(∀t∈Ioo h (l+T),v t<0):=by
 have g:=geometry hm hb hb' c hT per
 obtain⟨l,r,lh,hr,ht,rt,vl,vh,vr,eq,rise,fall⟩:=g.around upper
 have tr:T≤r-l:=by
  apply least (r-l) (subP.mpr (lh.trans hr))
  intro t
  have e:=projection hb hb' c eq.symm (vl.trans vr.symm) (t-l)
  rwa[show r+(t-l)=t+(r-l) by ring,show l+(t-l)=t by ring] at e
 have et:r=l+T:=by linarith only[tr,rt]
 rw[et] at fall
 exact⟨l,lh,ht,vl,vh,rise,fall⟩
lemma two_at {X v a:Fn}{b m T:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a) (hT:0<T)
  (per:∀t,X (t+T)=X t∧v (t+T)=v t∧a (t+T)=a t)
  (least:∀s:ℝ,0<s→
   (∀t,X (t+s)=X t∧v (t+s)=v t∧a (t+s)=a t)→T≤s)
  (h:∀t,X t≤X 0):
  ∃l,l<0∧0<l+T∧v l=0∧v 0=0∧
   (∀t∈Ioo l 0,0<v t)∧(∀t∈Ioo 0 (l+T),v t<0):=
 two_from_max hm hb hb' c hT per least h
lemma two {X v a:Fn}{b m T:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a) (hT:0<T)
  (per:∀t,X (t+T)=X t∧v (t+T)=v t∧a (t+T)=a t)
  (least:∀s:ℝ,0<s→
   (∀t,X (t+s)=X t∧v (t+s)=v t∧a (t+s)=a t)→T≤s):
  Phase.Two v T:=by
 have g:=geometry hm hb hb' c hT per
 obtain⟨_,h,_,_,he⟩:=Phase.extrema g.pX g.posT g.dX
 obtain⟨l,lh,ht,vl,vh,rise,fall⟩:=two_from_max hm hb hb' c hT per least
  (show ∀t,X t≤X h from λ t↦(he t).2)
 exact⟨l,h,lh,ht,vl,vh,λ t hh↦(rise t hh).ne',λ t hh↦(fall t hh).ne⟩
lemma exists_least {X v a:Fn}{b m:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a):
  ∃T:ℝ,0<T∧(∀t,X (t+T)=X t∧v (t+T)=v t∧a (t+T)=a t)∧
   ∀s:ℝ,0<s→
    (∀t,X (t+s)=X t∧v (t+s)=v t∧a (t+s)=a t)→T≤s:=by
 obtain⟨T,hT,per⟩:=c.2.2.1
 have g:=geometry hm hb hb' c hT per
 obtain⟨_,h,_,_,he⟩:=Phase.extrema g.pX g.posT g.dX
 obtain⟨l,r,lh,hr,_,_,vl,_,vr,eq,rise,fall⟩:=g.around
  (show ∀t,X t≤X h from λ t↦(he t).2)
 refine⟨r-l,subP.mpr (lh.trans hr),?_,?_⟩
 ·intro t
  have e:=projection hb hb' c eq.symm (vl.trans vr.symm) (t-l)
  rwa[show r+(t-l)=t+(r-l) by ring,show l+(t-l)=t by ring] at e
 intro s hs p
 by_contra! hn
 have hv:=(p l).2.1.trans vl
 rcases ltTri (l+s) h with h'|h'|h'
 ·exact(rise (l+s) ⟨lt_add_of_pos_right _ hs,h'⟩).ne' hv
 ·have mono:SMOn X (Icc l h):=by
   have cx:Cts X:=contIff.mpr λ t↦(g.dX t).continuousAt
   apply strictOnD (cvxIcc _ _) cx.continuousOn
   intro t ht
   rw[intIcc] at ht
   rw[(g.dX t).deriv]
   exact mulP (rise t ht) (g.pos t)
  have xl:=mono (leftIcc.mpr lh.le) (rightIcc.mpr lh.le) lh
  exact xl.ne ((p l).1.symm.trans (argEq X h'))
 ·exact(fall (l+s) ⟨h',by linarith only[hn]⟩).ne hv
lemma multiple {X v a:Fn}{T:ℝ}{S:ℝ}(hS:0<S)
  (perS:∀t,X (t+S)=X t∧v (t+S)=v t∧a (t+S)=a t)
  (leastS:∀s:ℝ,0<s→
   (∀t,X (t+s)=X t∧v (t+s)=v t∧a (t+s)=a t)→S≤s)
  (hT:0<T) (perT:∀t,X (t+T)=X t∧v (t+T)=v t∧a (t+T)=a t):
  ∃n:ℕ,0<n∧(n:ℝ)*S=T:=by
 let n:=⌊T/S⌋₊
 have le:(n:ℝ)*S≤T:=(leDiv hS).mp (Nat.floor_le (divP hT hS).le)
 have lt:T<((n:ℝ)+1)*S:=(divLt hS).mp (Nat.lt_floor_add_one _)
 have eq:(n:ℝ)*S=T:=by
  by_contra hn
  have sub {f:Fn}(ps:Per f S) (pt:Per f T):
    Per f (T-(n:ℝ)*S):=pt.sub_period (ps.nat_mul n)
  have low:=leastS _ (subP.mpr (le.lt_of_ne hn)) (λ t↦⟨
   sub (f:=X) (λ t↦(perS t).1) (λ t↦(perT t).1) t,
   sub (f:=v) (λ t↦(perS t).2.1) (λ t↦(perT t).2.1) t,
   sub (f:=a) (λ t↦(perS t).2.2) (λ t↦(perT t).2.2) t⟩)
  linarith only[lt,low]
 refine⟨n,Nat.pos_of_ne_zero ?_,eq⟩
 intro hn
 rw[hn,Nat.cast_zero,zero_mul] at eq
 exact hT.ne eq
end Cone
end
section
namespace Widen.Orb
open Function Bridge
private lemma ordered_periodic_max {w d:ℝ→ℝ}{T:ℝ}(ht:0<T)
  (per:Per w T) (der:∀t,HD w (d t) t):
  ∃u,d u=0∧∀t,w t≤w u:=by
 obtain⟨_,u,_,hu,h⟩:=Phase.extrema per ht der
 exact⟨u,hu,λ t↦(h t).2⟩
private def ordL (o:Orb) (b t:ℝ):=b+o.q t
private def ordZ (o:Orb) (b m t:ℝ):=b*(m-o.v t)-o.a t
private def ordered_S (o:Orb) (b m t:ℝ):=o.ordZ b m t-o.U t-o.ordL b t^2/2
private lemma lower_S (o:Orb) {m b:ℝ}(hb':b≤1/2) (hp:o.p=b*(1-b))
  (hq:∀t,-b< o.q t)
  (htan:∀t,o.q t*o.a t-o.U t*o.v t=
   -o.a t-o.p*o.v t-o.x t+o.p*m) (t:ℝ):
  -(1/216:ℝ)≤o.ordered_S b m t:=by
 let F:=λ t↦o.ordL b t^2*(o.ordL b t+(1-3*b)/2)
 have per:Per (λ t↦-o.ordered_S b m t) o.T:=by
  intro u
  simp only[ordered_S,ordL,ordZ,o.perq u,o.perv u,o.pera u,o.perU u]
 have der (u:ℝ):HD (λ t↦-o.ordered_S b m t)
   (-(F u-(1-b)*o.ordered_S b m u)) u:=by
  have da:=(o.ha u).congr_deriv (htan u)
  have dz:=(((o.hv u).const_sub m).const_mul b).sub da
  have dL:=(o.hq u).const_add b
  apply(((dz.sub (o.hU u)).sub ((dL.pow 2).div_const 2)).neg).congr_deriv
  simp only[ordered_S,ordZ,F,ordL,hp]
  ring
 obtain⟨u,hu,hmax⟩:=ordered_periodic_max o.posT per der
 have lp:0< o.ordL b u:=by unfold ordL; linarith only[hq u]
 have fp:-(1/432:ℝ)≤F u:=by
  unfold F
  linarith only[mulNN (sqNN (o.ordL b u-1/6)) (by linarith only[lp]:0≤o.ordL b u+1/12),
   mulNN (sqNN (o.ordL b u)) (subNN.mpr hb')]
 have bound:-(1/216:ℝ)≤o.ordered_S b m u:=by
  by_contra! hn
  linarith only[hu,fp,hb',mulLtL hn (by linarith only[hb']:0<1-b)]
 linarith only[bound,hmax t]
private lemma positive_residual (o:Orb) {m b:ℝ}(hb':b≤1/2) (hp:o.p=b*(1-b))
  (hU:∀t,0< o.U t) (hq:∀t,-b< o.q t)
  (htan:Motion o m) (t:ℝ):0< o.ordZ b m t-o.U t:=by
 let f:=λ t↦o.ordZ b m t-o.U t
 have per:Per f o.T:=by
  intro u
  simp only[f,ordZ,o.perv u,o.pera u,o.perU u]
 have der (u:ℝ):HD f ((b+o.q u)*o.U u-(1-b)*f u) u:=by
  have da:=(o.ha u).congr_deriv (htan u)
  have dz:=(((o.hv u).const_sub m).const_mul b).sub da
  apply(dz.sub (o.hU u)).congr_deriv
  simp only[f,ordZ,hp]
  ring
 obtain⟨u,_,hu,_,hmin⟩:=Phase.extrema per o.posT der
 suffices 0<f u from this.trans_le (hmin t).1
 apply posMulR _ (show 0≤1-b by linarith only[hb'])
 rw[←subEq.mp hu]
 exact mulP (by linarith only[hq u]) (hU u)
private lemma ordered_peak_ratio {x U dx dU:ℝ→ℝ}{T:ℝ}(ht:0<T)
  (px:Per x T) (pU:Per U T)
  (hx:∀t,HD x (dx t) t) (hU:∀t,HD U (dU t) t)
  (pos:∀t,0<U t):
  ∃u,dx u*U u-x u*dU u=0∧∀t,x t/U t≤x u/U u:=by
 have per:Per (λ t↦x t/U t) T:=by
  intro u
  simp only[px u,pU u]
 have der (u:ℝ):HD (λ t↦x t/U t)
   ((dx u*U u-x u*dU u)/U u^2) u:=(hx u).div (hU u) (pos u).ne'
 obtain⟨u,hu,hmax⟩:=ordered_periodic_max ht per der
 exact⟨u,(div_eq_zero_iff.mp hu).resolve_right (pow_ne_zero _ (pos u).ne'),hmax⟩
lemma upper_ratio (o:Orb) {m b:ℝ}(hb:0<b) (hb':b≤1/2) (hp:o.p=b*(1-b))
  (hU:∀t,0< o.U t) (hq:∀t,-b< o.q t)
  (htan:∀t,o.q t*o.a t-o.U t*o.v t=
   -o.a t-o.p*o.v t-o.x t+o.p*m) (t:ℝ):
  o.x t/o.U t<m+1-b+1/8:=by
 obtain⟨u,hu,hmax⟩:=ordered_peak_ratio o.posT o.perx o.perU o.hx o.hU hU
 have hx:o.x u=(o.v u+(1+o.q u))*o.U u:=by
  apply mul_left_cancel₀ (o.posx u).ne'
  linarith only[hu]
 have hy:b*o.ordL b u*(m-o.v u)=
   (1+o.q u)*(o.ordZ b m u-o.U u):=by
  have hh:=htan u
  rw[hp] at hh
  unfold ordL ordZ
  linarith only[hh,hx]
 have l:0< o.ordL b u:=by unfold ordL; linarith only[hq u]
 have hv:o.ordL b u-1/8<m-o.v u:=by
  apply lt_of_mul_lt_mul_left _ (mulP hb l).le
  rw[hy]
  have he:1/2+o.ordL b u≤1+o.q u:=by unfold ordL; linarith only[hb']
  rcases lt_or_ge (o.ordL b u) (1/8) with hs | hs
  ·exact(mulPN (mulP hb l) (subN.mpr hs)).trans
    (mulP (by linarith only[he,l]) (o.positive_residual hb' hp hU hq htan u))
  have low:o.ordL b u^2/2-1/216≤o.ordZ b m u-o.U u:=by
   have aux:=o.lower_S hb' hp hq htan u
   unfold ordered_S at aux
   linarith only[aux]
  have pos:0≤o.ordL b u^2/2-1/216:=by
   nlinarith only[hs,sqNN (o.ordL b u-1/8)]
  calc
   _≤(1/2)*o.ordL b u*(o.ordL b u-1/8):=
    mulLeR (mulLeR hb' l.le) (subNN.mpr hs)
   _<(1/2+o.ordL b u)*(o.ordL b u^2/2-1/216):=by
    linarith only[mulNN l.le (sqNN (o.ordL b u-1/4)),hs]
   _≤_:=mulLe he low pos (by linarith only[l,he])
 apply lt_of_le_of_lt (hmax t)
 rw[hx,mulDivR _ (hU u).ne']
 unfold ordL at hv
 linarith only[hv]
lemma ordBar (o:Orb) {m b:ℝ}(hb:0<b) (hb':b≤1/2) (hp:o.p=b*(1-b))
  (hU:∀t,0< o.U t) (hq:∀t,-b< o.q t)
  (htan:∀t,o.q t*o.a t-o.U t*o.v t=
   -o.a t-o.p*o.v t-o.x t+o.p*m) (t:ℝ):
  o.dq t<(b+o.q t)*(m+1/8-(b+o.q t)):=by
 have hl (u:ℝ):0< o.ordL b u:=by unfold ordL; linarith only[hq u]
 have pl:Per (o.ordL b) o.T:=by intro u; unfold ordL; rw[o.perq u]
 have dl (u:ℝ):HD (o.ordL b) (o.dq u) u:=(o.hq u).const_add b
 obtain⟨u,hu,hmax⟩:=ordered_peak_ratio o.posT o.perU pl o.hU dl hl
 have ha:o.U u/o.ordL b u+b=o.x u/o.U u:=by
  rw[div_add' _ _ _ (hl u).ne',div_eq_div_iff (hl u).ne' (hU u).ne']
  unfold ordL dq at*
  rw[hp] at hu
  linarith only[hu]
 have hh:=o.upper_ratio hb hb' hp hU hq htan u
 have ub:o.U t/o.ordL b t<m+1-2*b+1/8:=by linarith only[hh,ha,hmax t]
 have hu':=(divLt (hl t)).mp ub
 unfold ordL at hu'
 unfold dq
 rw[hp]
 linarith only[hu']
end Widen.Orb
end
section
namespace SecondWeight
open Coeff
private def pol (s L k:ℝ):=
 2*s^2*(s^2+k)-L*(13/8-L)*(3*(9/100)*s^2+((9/100)^2+8*k)*s+3*(9/100)*k)
private lemma pos_aux {L z:ℝ}(hl:0<L) (hz:0≤z):
  0<pol (1/2+L+z) L (7/20):=by
 by_cases h:L≤1/3
 ·have hx:0<(3:ℝ)/10-135173*L/160000:=by linarith only[h]
  have hp:0≤pol (1/2+L+z) L (7/20)-(3/10-135173*L/160000):=by
   unfold pol
   ring_nf
   positivity
  linarith only[hx,hp]
 ·have hy:0<L-1/3:=by linarith only[h]
  suffices h':∀y:ℝ,0<y→0<pol (1/2+(1/3+y)+z) (1/3+y) (7/20) by
   simpa using h' (L-1/3) hy
  intro y hy'
  unfold pol
  ring_nf
  positivity
private lemma pos_pol {s L k:ℝ}(hl:0<L) (hs:1/2+L≤s) (hk:0<k)
  (hk':k<7/20):0<pol s L k:=by
 obtain⟨z,hz,rfl⟩:=exists_nonneg_add_of_le hs
 have h1:0<pol (1/2+L+z) L 0:=by
  unfold pol
  ring_nf
  positivity
 have h2:=pos_aux hl hz
 have h3:=mulP h1 (subP.mpr hk')
 have h4:=mulP h2 hk
 unfold pol at*
 linarith only[h3,h4]
lemma low_coefficient {p d k m s L w:ℝ}(hp:0<p) (hp':p≤1/4)
  (hm:m≤3/2) (hd:0<d) (he:(1+d)*(d^2+d+p)=p*m)
  (hk:k=d^2+d+p) (hl:0<L) (hs:1/2+L≤s) (hw:w<L*(m+1/8-L)):
  w*numer d k s<s*(2*s+d)*denom d k s:=by
 have hd':d<9/100:=by
  by_contra! h
  have h1:(9/100:ℝ)^2≤d^2:=by nlinarith only[h]
  have h2:=mulLe (add_le_add_right h (1:ℝ))
   (add_le_add_left (addLe h1 h) p) (by positivity) (by positivity)
  linarith only[he,h2,hp',mulLeL hm hp.le]
 have hk0:0<k:=by rw[hk]; positivity
 have hku:k<7/20:=by nlinarith only[hd,hd',hp',hk]
 have hs0:0<s:=by linarith only[hl,hs]
 have hn:0<numer d k s:=by unfold numer; positivity
 have hr:0<s*(2*s+d)*denom d k s:=by unfold denom; positivity
 by_cases h:w≤0
 ·exact lt_of_le_of_lt (mulNP h hn.le) hr
 have hw':w<L*(13/8-L):=by
  linarith only[hw,mulLeL hm hl.le]
 have hx:numer d k s≤3*(9/100)*s^2+((9/100)^2+8*k)*s+3*(9/100)*k:=by
  unfold numer
  have h2:d^2≤(9/100)^2:=by nlinarith only[hd,hd']
  linarith only[mulLeR hd'.le (sqNN s),
   mulLeR h2 hs0.le,mulLeR hd'.le hk0.le]
 have hxx:=mulLeL hx (le_of_not_ge h)
 have hp0:=pos_pol hl hs hk0 hku
 unfold pol at hp0
 have hu:2*s^2*(s^2+k)≤s*(2*s+d)*denom d k s:=by
  unfold denom
  rw[←subNN]
  ring_nf
  positivity
 linarith only[hp0,hu,hxx,mulLtR hw' (hn.trans_le hx)]
end SecondWeight
end
section
namespace NewWeight
open Chord
private def N (p d x r:ℝ):ℝ:=
 let h:=p-x*(1-x)
 p*d+((x+2)*(p*d+h*x)-x^3)*r+(p*d+h*x-x^2)*r^2
private lemma positive_N {p d x r:ℝ}(hx:0<x) (hx':x<1/2)
  (hp:x*(1-x)≤p) (hd:1/2≤d) (hr:0< r) (hu:r<d+9/8-x):
  0<N p d x r:=by
 have ht:0<1-x:=by linarith only[hx']
 have hpx:0<p:=(mulP hx ht).trans_le hp
 have h0:x*(1-x)/2≤p*d:=by
  linarith only[hp,mulLeL hd hpx.le]
 have h1:x/4≤p*d:=by
  linarith only[h0,mulLtL hx' hx]
 have h2:x*(1-x)/2≤p*d+(p-x*(1-x))*x:=
  h0.trans (leAddR (mulNN (subNN.mpr hp) hx.le))
 have ha:3*x/8≤(x+2)*(p*d+(p-x*(1-x))*x)-x^3:=by
  have h:0<x*(1/2-x)*(3*x/2+5/4):=by
   have hx'':=subP.mpr hx'
   positivity
  linarith only[h,mulLeL h2 (by positivity:0≤x+2)]
 unfold N
 dsimp only
 by_cases hr':r<2
 ·have hb:-x/4≤p*d+(p-x*(1-x))*x-x^2:=by
   linarith only[h2,mulLtR hx' hx]
  have h:0<x*(2-r)*(1+2*r)/8:=by
   have h3:=subP.mpr hr'
   positivity
  linarith only[h,h1,mulLeR ha hr.le,
   mulLeR hb (sqNN r)]
 have hd':7/8+x<d:=by linarith only[hu,leNot hr']
 have h3:x<(7/8+x)*(1-x):=by
  linarith only[hx',mulLtL hx' hx]
 have hb:0<p*d+(p-x*(1-x))*x-x^2:=by
  linarith only[mulLtL h3 hx,mulLtL hd' hpx,
   mulLeR hp (by positivity:0≤7/8+x),
   mulNN (subNN.mpr hp) hx.le]
 linarith only[h1,hx,mulLeR ha hr.le,
  mulNN hb.le (sqNN r),mulP hx hr]
private lemma left_slope {x p d:ℝ}
  (hx:0<x) (hx':x<1/2) (hp:x*(1-x)≤p) (hp':p≤1/4)
  (hd:1/2≤d):
  0<(1-2*x)*(p*(d+1)-P p (-x))-x*P' p (-x):=by
 have ht:0<1-x:=by linarith only[hx']
 have hpx:0<p:=(mulP hx ht).trans_le hp
 have h0:x*(1-x)/2≤p*d:=by
  linarith only[hp,mulLeL hd hpx.le]
 have h1:x*(1-2*x)<1-x:=by linarith only[hx',sqNN x]
 have h2:0<1-2*x:=by linarith only[hx']
 unfold P P'
 linarith only[mulLeR h0 h2.le,
  mulLeR hp' (sqNN x),mulLtR h1 (mulP hx h2)]
private def poly (a c j k x t:ℝ):ℝ:=
 a*t^2+c*t-j-k*t^3*(t-3*x)
private lemma between {a c j k x z t:ℝ}(hj:0<j) (hk:0<k)
  (hx:x<1/2) (ht:1<t) (hz:t<z)
  (hl:0<poly a c j k x 1) (hr:poly a c j k x z=0):
  0<poly a c j k x t:=by
 have tz:1<z:=ht.trans hz
 have pt:0<t:=zeroLt.trans ht
 have pz:0<z:=pt.trans hz
 have t1:=subP.mpr ht
 have z1:=subP.mpr tz
 have zt:=subP.mpr hz
 have hs:0<t+z+1-3*x:=by linarith only[ht,hx,hz]
 have ident:z*(z-1)*poly a c j k x t=
   z*t*(z-t)*poly a c j k x 1+t*(t-1)*poly a c j k x z+
   (t-1)*(z-t)*(z-1)*(j+z*t*k*(t+z+1-3*x)):=by
  unfold poly
  ring
 apply posMulR _ (mulP pz z1).le
 rw[ident,hr,mulZ,addZ]
 positivity
def deficit (p m x k K q:ℝ):ℝ:=
 K*q-(1/(1+q+x)^2+k)*(P p q-p*m)
private def aux (p m x k K t:ℝ):ℝ:=
 poly (K-1-k*(p-x+3*x^2)) (3*x-(p*m-P p (-x)))
  (p*(m+x)+x^2*(1+x)) k x t
private lemma endpoint {p m x r k K:ℝ}(hx:0<x)
  (hK:K*x=(1+k)*(p*m-P p (-x)))
  (hk:N p (m-1) x r=k*(icept p (-x) r-p*m)*(1+x+r)^2):
  aux p m x k K (1+x+r)=0:=by
 have hv:x*aux p m x k K (1+x+r)=0:=by
  unfold aux poly
  unfold P at hK⊢
  unfold N icept at hk
  dsimp only at hk
  linear_combination (1+x+r)^2*hK+hk
 exact(mulEq.mp hv).resolve_left hx.ne'
private lemma deficit_eq {p m x k K q:ℝ}(ht:0<1+q+x)
  (hK:K*x=(1+k)*(p*m-P p (-x))):
  (1+q+x)^2*deficit p m x k K q=(q+x)*aux p m x k K (1+q+x):=by
 unfold deficit aux poly
 unfold P at hK⊢
 field_simp
 linear_combination-(1+q+x)^2*hK
private lemma left_aux {p m x k K:ℝ}(hx:0<x) (hx':x<1/2)
  (hp:x*(1-x)≤p) (hp':p≤1/4) (hm:3/2≤m)
  (hK:K*x=(1+k)*(p*m-P p (-x))) (hk:0<k) (hb:0<p*m-P p (-x)):
  0<aux p m x k K 1:=by
 have h:=left_slope hx hx' hp hp' (show 1/2≤m-1 by linarith only[hm])
 rw[subAdd] at h
 have hpos:=mulP (by positivity:0<1+k) h
 have hl:=mulP (mulP hk hx) hb
 apply posMulR _ hx.le
 unfold aux poly
 unfold P' at hpos
 unfold P at hK hpos hl⊢
 linarith only[hK,hpos,hl]
lemma shifted_chord {p m b x r:ℝ}(hx:0<x) (hxb:x<b)
  (hb:b≤1/2) (hp:p=b*(1-b)) (hm:3/2≤m)
  (hr:0< r) (hu:r<m+1/8-b) (hd:0< icept p (-x) r-p*m):
  ∃k K:ℝ,0<k∧0<K∧deficit p m x k K (-x)=0∧deficit p m x k K r=0∧
   ∀q,-x<q→q< r→0<deficit p m x k K q:=by
 have hx':=hxb.trans_le hb
 have hpx:x*(1-x)≤p:=by
  rw[hp]
  linarith only[mulP (subP.mpr hxb) (show 0<1-b-x by linarith only[hx',hb])]
 have hp':p≤1/4:=by rw[hp]; linarith only[sqNN (b-1/2)]
 have hp0:=(mulP hx (show 0<1-x by linarith only[hx'])).trans_le hpx
 have hn:=positive_N hx hx' hpx (show 1/2≤m-1 by linarith only[hm]) hr
  (by linarith only[hu,hxb])
 have hm0:0<m:=by linarith only[hm]
 have hB:0<p*m-P p (-x):=by
  have hd':0<m-1:=by linarith only[hm]
  unfold P
  linarith only[mulP hp0 hd',mulP hx hp0,mulNN hx.le (sqNN (1-x))]
 let k:=N p (m-1) x r/((icept p (-x) r-p*m)*(1+x+r)^2)
 let K:=(1+k)*(p*m-P p (-x))/x
 have hz:0<1+x+r:=by positivity
 have hden:=mulP hd (sq_pos_of_pos hz)
 have hk:0<k:=divP hn hden
 have hK:0<K:=divP (mulP (by positivity) hB) hx
 have hK':K*x=(1+k)*(p*m-P p (-x)):=divMul _ hx.ne'
 have hk':N p (m-1) x r=k*(icept p (-x) r-p*m)*(1+x+r)^2:=by
  rw[mulA]
  exact(divMul _ hden.ne').symm
 have he:=endpoint hx hK' hk'
 refine⟨k,K,hk,hK,?_,?_,?_⟩
 ·have ht:0<1+-x+x:=by linarith
  have hh:=deficit_eq ht hK'
  rw[neg_add_cancel,zero_mul] at hh
  exact(mulEq.mp hh).resolve_left (sq_pos_of_pos ht).ne'
 ·have ht:0<1+r+x:=by positivity
  have hh:=deficit_eq ht hK'
  rw[show 1+r+x=1+x+r by ring,he,mulZ] at hh
  exact(mulEq.mp hh).resolve_left (sq_pos_of_pos hz).ne'
 intro q hl hu'
 have ht:1<1+q+x:=by linarith only[hl]
 have ht':=zeroLt.trans ht
 have hq:0<aux p m x k K (1+q+x):=
  between (by positivity) hk hx' ht (by linarith only[hu'])
   (left_aux hx hx' hpx hp' hm hK' hk hB) he
 apply posMulR _ (sq_pos_of_pos ht').le
 rw[deficit_eq ht' hK']
 exact mulP (by linarith only[hl]) hq
end NewWeight
end
section
namespace NewWeight
open Chord Widen Bridge Set Function MeasureTheory
private lemma cubic {L:ℝ}(h:L<5/4):
  0< -4*L^3+67*L^2/2-153*L/8+3:=by
 by_cases h':L≤1/2
 ·linarith only[sqNN (56*L-17),mulLeR h' (sqNN L)]
 have hd:0<L-1/2:=subP.mpr (lt_of_not_ge h')
 linarith only[hd,sqNN (L-1/2),mulLeR h.le (sqNN L)]
private lemma lower_range {s c L m w:ℝ}
  (hc:1/2≤c) (hl:0<L) (hs:s=c+L) (hm:m≤11*c)
  (hw:w<L*(m+1/8-L)) (hu:s<7/4):
  3*w/(2*s+1)-2*w/3<s:=by
 have hs0:0<s:=by linarith only[hs,hc,hl]
 have h1:L<5/4:=by linarith only[hu,hs,hc]
 have h2:0<40*L^2-41*L/2+9:=by linarith only[sqNN (160*L-41)]
 have h3:0<7-4*s:=by linarith only[hu]
 have h4:w<L*(11*c+1/8-L):=by
  linarith only[hw,mulLeL hm hl.le]
 have h5:0<3*s*(2*s+1)-L*(11*c+1/8-L)*(7-4*s):=by
  rw[hs]
  linarith only[cubic h1,mulNN (subNN.mpr hc) h2.le,
   mulNN (sqNN (c-1/2)) (by positivity:0≤44*L+6)]
 field_simp
 linarith only[h5,mulLtR h4 h3]
lemma upper_bracket {c L m s w B D x:ℝ}
  (hc:1/2≤c) (hl:0<L) (hs:s=c+L) (hm:m≤11*c)
  (hw:w<L*(m+1/8-L)) (hb:0≤B) (hd:0<D)
  (hg:w*B<max 3 (s+1/4)*D) (hx:0<x) (hx':x≤1/2):
  0<D+(s-3*x*w/(s+x))*B/2:=by
 have hs0:0<s:=by linarith only[hs,hc,hl]
 by_cases h:w≤0
 ·have h1:3*x*w/(s+x)≤0:=divNP
   (mulNP' (by positivity) h) (by positivity)
  linarith only[hd,mulNN (subNN.mpr (h1.trans hs0.le)) hb]
 have h1:3*x*w/(s+x)≤3*w/(2*s+1):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only[mulLeR hx' (mulP hs0 (lt_of_not_ge h)).le]
 have h2:=mulLeR h1 hb
 by_cases hu:s<7/4
 ·rw[max_eq_left (by linarith only[hu]:s+1/4≤3)] at hg
  linarith only[hg,h2,mulLeR (lower_range hc hl hs hm hw hu).le hb]
 have h3:3*max 3 (s+1/4)≤2*(2*s+1):=by
  rw[mul_max_of_nonneg _ _ (by norm_num:(0:ℝ)≤3)]
  exact max_le (by linarith only[leNot hu]) (by linarith only[hs0])
 have h4:3*w/(2*s+1)*B<2*D:=by
  rw[div_mul_eq_mul_div,divLt (by positivity)]
  linarith only[hg,mulLeR h3 hd.le]
 linarith only[h4,h2,mulNN hs0.le hb]
private def weight (x k q:ℝ):=1/(1+q+x)^2+k
private def weightD (x q:ℝ):=-(2/(1+q+x)^3)
private def adjust (x q:ℝ):=-(1+q)/(1+q+x)^3
private def adjustD (x q:ℝ):=(2*(1+q)-x)/(1+q+x)^4
private lemma weight_rule (x k q:ℝ) (h:0<1+q+x):
  HD (weight x k) (weightD x q) q:=by
 apply(((dConst q (1:ℝ)).div ((((dId q).const_add 1).add_const x).pow 2)
  (sq_pos_of_pos h).ne').add_const k).congr_deriv
 unfold weightD
 simp only[Pi.pow_apply]
 field_simp
 ring
private lemma adjust_rule (x q:ℝ) (h:0<1+q+x):
  HD (adjust x) (adjustD x q) q:=by
 have hq:=(dId q).const_add 1
 apply(hq.neg.div ((hq.add_const x).pow 3) (pow_ne_zero 3 h.ne')).congr_deriv
 unfold adjustD
 simp only[Pi.neg_apply,Pi.pow_apply]
 field_simp
 ring
private def deficitD (p m x k K q:ℝ):=
 K-(weightD x q*(P p q-p*m)+weight x k q*P' p q)
private lemma deficit_rule {q:ℝ→ℝ}{t v:ℝ}(p m x k K:ℝ)
  (h:HD q v t) (ht:0<1+q t+x):
  HD (λ t↦deficit p m x k K (q t)) (deficitD p m x k K (q t)*v) t:=by
 have hp:HD (λ t↦P p (q t)) (P' p (q t)*v) t:=by
  apply((h.const_add 1).mul (((h.pow 2).add h).add_const p)).congr_deriv
  simp only[P',Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring
 apply((h.const_mul K).sub (((weight_rule x k (q t) ht).comp t h).mul
   (hp.sub_const (p*m)))).congr_deriv
 simp only[deficitD,comp_apply]
 ring
private def prim {o:Orb}(z:VarT o) (x k t:ℝ):=
 weight x k (o.q t)*Period.A z t+adjust x (o.q t)*z.R t
private lemma algebra {s q x k K p m D R R' A Q e u:ℝ}(ht:0<1+q+x)
  (hs:s=1+q)
  (split:(P p q-p*m)*Q-u*A=D+((1+q)/2-u)*R+(1+q)/2*R'):
  weightD x q*u*A+weight x k q*(P' p q*Q+(P p q-p*m)*e)+
    (adjustD x q*u*R+adjust x q*R')=
  K*(Q+q*e)-(deficitD p m x k K q*Q+deficit p m x k K q*e)+
    (-weightD x q)*(D+(s-3*x*u/(s+x))*R/2):=by
 rw[hs]
 have h1:adjust x q=(1+q)*weightD x q/2:=by
  unfold adjust weightD
  ring
 have h2:adjustD x q*u=weightD x q*(3*x*u/(1+q+x)/2-u):=by
  unfold adjustD weightD
  field_simp
  ring
 rw[h1,h2]
 unfold deficitD deficit weight
 linear_combination-weightD x q*split
private lemma prim_rule {o:Orb}(z:VarT o) {m x k K t:ℝ}(jet:PJet z) (motion:Motion o m)
  (h:0<1+o.q t+x):
  HD (prim z x k) (K*(z.qI t+o.q t*z.rate t)-
    (deficitD o.p m x k K (o.q t)*z.qI t+deficit o.p m x k K (o.q t)*z.rate t)+
   (-weightD x (o.q t))*(z.D t+(1+o.q t-3*x*o.dq t/(1+o.q t+x))*z.R t/2)) t:=by
 have dh:=(weight_rule x k (o.q t) h).comp t (o.hq t)
 have dj:=(adjust_rule x (o.q t) h).comp t (o.hq t)
 apply((dh.mul (Period.hA z motion jet.dy jet.dv t)).add
  (dj.mul (Period.hR z jet.dy t))).congr_deriv
 simp only[Function.comp_apply]
 exact algebra h rfl (Period.split z motion t)
private lemma cofactor_nonneg {o:Orb}(z:VarT o) (t:ℝ):0≤z.R t:=by
 have hp:=z.posD t
 have hw:=o.posW t
 apply nnMulR _ (o.posE t)
 rw[z.cofactor]
 positivity
private lemma variation {o:Orb}(z:VarT o) {m x k K b:ℝ}(hb:b≤1/2) (hx:0<x) (hxb:x<b)
  (upper:m≤11*(1-b)) (motion:Motion o m) (jet:PJet z)
  (hq:∀t,-b< o.q t)
  (s1:∀t,o.dq t<(b+o.q t)*(m+1/8-(b+o.q t)))
  (s2:∀t,o.dq t*z.R t<max 3 (1+o.q t+1/4)*z.D t)
  (hK:0<K)
  (neg:(∫ t in (0:ℝ)..o.T,deficitD o.p m x k K (o.q t)*z.qI t+
     deficit o.p m x k K (o.q t)*z.rate t)<0):
  (∫ t in (0:ℝ)..o.T,z.qI t+o.q t*z.rate t)<0:=by
 let f:=λ t↦deficit o.p m x k K (o.q t)
 let g:=λ t↦deficitD o.p m x k K (o.q t)
 let L:=λ t↦z.qI t+o.q t*z.rate t
 let J:=λ t↦g t*z.qI t+f t*z.rate t
 let F:=λ t↦∫ y in (0:ℝ)..t,K*L y-J y
 have ht (t:ℝ):0<1+o.q t+x:=by linarith only[hx,hq t,hb]
 have cq:Cts o.q:=contIff.mpr λ t↦(o.hq t).continuousAt
 have cQ:Cts z.qI:=contIff.mpr λ t↦(z.hqI t).continuousAt
 have ce:=jet.ce
 have cf:Cts f:=by
  unfold f deficit P
  fun_prop (disch:=intro t; exact pow_ne_zero _ (ht t).ne')
 have cg:Cts g:=by
  unfold g deficitD weight weightD P P'
  fun_prop (disch:=intro t; exact pow_ne_zero _ (ht t).ne')
 have cJ:Cts J:=(cg.mul cQ).add (cf.mul ce)
 have cL:Cts (λ t↦K*L t):=cConst.mul (cQ.add (cq.mul ce))
 have cj:=cL.sub cJ
 have dF (t:ℝ):HD F (K*L t-J t) t:=
  intDer (cj.intervalIntegrable 0 t)
   cj.aestronglyMeasurable.stronglyMeasurableAtFilter cj.continuousAt
 have inc:StrictMono (λ t↦prim z x k t-F t):=by
  apply strictMono_of_deriv_pos
  intro t
  have hs:=upper_bracket (by linarith only[hb]:1/2≤1-b)
   (by linarith only[hq t]:0<b+o.q t) (by ring:1+o.q t=1-b+(b+o.q t))
   upper (s1 t) (cofactor_nonneg z t) (z.posD t) (s2 t) hx (hxb.le.trans hb)
  have hw:0< -weightD x (o.q t):=by
   unfold weightD
   rw[neg_neg]
   exact divP (by norm_num) (powP (ht t) _)
  have hd:=(prim_rule z (k:=k) (K:=K) jet motion (ht t)).sub (dF t)
  change 0<deriv (prim z x k-F) t
  rw[hd.deriv]
  unfold J L f g
  linarith only[mulP hw hs]
 have he:prim z x k o.T=prim z x k 0:=by
  have h:Per (prim z x k) o.T:=by
   intro t
   simp only[prim,Period.A,VarT.R,Orb.dq,o.perU t,o.perq t,o.perv t,
    z.perqI t,z.perUI t,jet.cy t,jet.cv t]
  simpa using h 0
 have cmp:=inc o.posT
 simp only[he,F,intSame,subZ] at cmp
 rw[intDiff (cL.intervalIntegrable _ _) (cJ.intervalIntegrable _ _),
  intCMul] at cmp
 change(∫ t in (0:ℝ)..o.T,J t)<0 at neg
 apply neg_of_mul_neg_right _ hK.le
 change K*(∫ t in (0:ℝ)..o.T,L t)<0
 linarith only[cmp,neg]
private lemma high {o:Orb}(z:VarT o) {m b mid:ℝ}
  (hb:b≤1/2) (hp:o.p=b*(1-b)) (hm:3/2≤m) (upper:m≤11*(1-b))
  (motion:Motion o m) (jet:PJet z) (arcs:Arcs o mid)
  (hq:∀t,-b< o.q t)
  (s1:∀t,o.dq t<(b+o.q t)*(m+1/8-(b+o.q t)))
  (s2:∀t,o.dq t*z.R t<max 3 (1+o.q t+1/4)*z.D t)
  (hD:0< icept o.p (o.q 0) (o.q mid)-o.p*m):
  (∫ t in (0:ℝ)..o.T,z.qI t+o.q t*z.rate t)<0:=by
 have hm0:=arcs.ascent.2.trans arcs.descent.1
 have hm':mid< o.T:=arcs.descent.2.trans (add_lt_of_neg_left _ arcs.ascent.1)
 have hr:=peak_positive arcs
 have cq:Cts o.q:=contIff.mpr λ t↦(o.hq t).continuousAt
 have cQ:Cts z.qI:=contIff.mpr λ t↦(z.hqI t).continuousAt
 have hx:0< -o.q 0:=by
  by_contra! h
  have pos:0<∫ t in (0:ℝ)..o.T,o.q t:=by
   apply intPos o.posT cq.continuousOn
   ·intro t _
    linarith only[(arcs.levels t).1,h]
   exact⟨mid,⟨hm0.le,hm'.le⟩,hr⟩
  rw[slope_mean] at pos
  exact(lt_irrefl _ pos)
 have hu:o.q mid<m+1/8-b:=by
  have h:=s1 mid
  rw[arcs.peak] at h
  linarith only[posMulR h (by linarith only[hq mid])]
 let x:=-o.q 0
 have hxb:x<b:=by unfold x; linarith only[hq 0]
 have hl:-x=o.q 0:=neg_neg _
 obtain⟨k,K,_,hK,left,right,interior⟩:=
  shifted_chord hx hxb hb hp hm hr hu (by rw[hl]; exact hD)
 rw[hl] at left interior
 apply variation z (k:=k) hb hx hxb upper motion jet hq s1 s2 hK
 let f:=λ t↦deficit o.p m x k K (o.q t)
 let g:=λ t↦deficitD o.p m x k K (o.q t)
 let V:=λ t↦z.UI t-(1+2*o.q t)*z.qI t
 have ht (t:ℝ):0<1+o.q t+x:=by linarith only[hx,hq t,hb]
 have df (t:ℝ):HD f (g t*o.dq t) t:=
  deficit_rule o.p m x k K (o.hq t) (ht t)
 have cg:Cts g:=by
  unfold g deficitD weight weightD P P'
  fun_prop (disch:=intro t; exact pow_ne_zero _ (ht t).ne')
 have cf:Cts f:=contIff.mpr λ t↦(df t).continuousAt
 have turn (t:ℝ) (h:o.dq t=0):f t=0∧o.ddq t≠0:=by
  refine⟨?_,left_ne_zero_of_mul (o.critical h).ne'⟩
  unfold f
  rcases arcs.all_turns t h with a | a
  ·rwa[a]
  ·rwa[a]
 have last:o.dq o.T=0:=by
  have per:Per o.dq o.T:=by
   intro t
   simp only[Orb.dq,o.perq t,o.perU t]
  simpa only[zeroAdd,arcs.start] using per 0
 have reg (t:ℝ) (h:t∈Ioo 0 o.T) (hne:t≠mid):
   o.dq t≠0∧0<f t:=by
  obtain⟨hn,ha,hb'⟩:=arcs.regular t h hne
  exact⟨hn,interior _ ha hb'⟩
 have h₁:=arc (V:=V) hm0 df o.hdq z.hqI cg jet.ce turn ⟨arcs.start,arcs.peak⟩
  (λ t h↦reg t ⟨h.1,h.2.trans hm'⟩ h.2.ne) z.widening
 have h₂:=arc (V:=V) hm' df o.hdq z.hqI cg jet.ce turn ⟨arcs.peak,last⟩
  (λ t h↦reg t ⟨hm0.trans h.1,h.2⟩ h.1.ne') z.widening
 have cj:Cts (λ t↦g t*z.qI t+f t*z.rate t):=(cg.mul cQ).add (cf.mul jet.ce)
 have hn:=add_neg h₁ h₂
 rw[intAdj (cj.intervalIntegrable 0 mid)
   (cj.intervalIntegrable mid o.T)] at hn
 exact hn
private lemma low {o:Orb}(z:VarT o) {m b d:ℝ}
  (hb:b≤1/2) (hp:o.p=b*(1-b)) (hm:m≤3/2)
  (motion:Motion o m) (jet:PJet z)
  (hq:∀t,-b< o.q t) (hp0:0< o.p)
  (s1:∀t,o.dq t<(b+o.q t)*(m+1/8-(b+o.q t)))
  (hd:0<d) (root:P o.p d=o.p*m):
  (∫ t in (0:ℝ)..o.T,z.qI t+o.q t*z.rate t)<d*(∫ t in (0:ℝ)..o.T,z.rate t):=by
 have hp':o.p≤1/4:=by rw[hp]; linarith only[sqNN (b-1/2)]
 have hs (t:ℝ):0<1+o.q t:=by linarith only[hq t,hb]
 refine Period.estimate_of_weight z hp0 hd root hs ?_ motion jet.cy jet.cv jet.dy jet.dv jet.ce
 intro t
 have hL:0<b+o.q t:=by linarith only[hq t]
 have h:=SecondWeight.low_coefficient hp0 hp' hm hd root rfl hL
  (by linarith only[hb]:1/2+(b+o.q t)≤1+o.q t) (s1 t)
 have hden:0<Coeff.denom d (d^2+d+o.p) (1+o.q t):=by
  have hs0:=hs t
  unfold Coeff.denom
  positivity
 rw[(Coeff.psi_deriv hden).deriv,(Coeff.theta_deriv hden).deriv,neg_mul_neg,
  mul_neg,←sub_eq_add_neg]
 generalize d^2+d+o.p=k at h hden⊢
 field_simp
 linarith only[h]
lemma negative {o:Orb}(z:VarT o) {b m mid:ℝ}(hb:0<b) (hb':b≤1/2) (hp:o.p=b*(1-b))
  (hm:1<m) (upper:m≤11*(1-b)) (motion:Motion o m) (jet:PJet z)
  (arcs:Arcs o mid)
  (s1:∀t,o.dq t<(b+o.q t)*(m+1/8-(b+o.q t)))
  (s2:∀t,o.dq t*z.R t<max 3 (1+o.q t+1/4)*z.D t):
  (∫ t in (0:ℝ)..o.T,z.qI t+o.q t*z.rate t)<0:=by
 have hb1:b<1:=by linarith only[hb']
 have hp0:0< o.p:=hp.symm▸mulP hb (subP.mpr hb1)
 have hq:=slope_lower o hb1 hp
 have hl:-(1/2:ℝ)< o.q 0:=by linarith only[hq 0,hb']
 have hm0:0<mid:=arcs.ascent.2.trans arcs.descent.1
 have hm':mid< o.T:=
  arcs.descent.2.trans (add_lt_of_neg_left _ arcs.ascent.1)
 have turn (t:ℝ) (h:o.dq t=0):
   (o.q t=o.q 0∨o.q t=o.q mid)∧o.ddq t≠0:=
  ⟨arcs.all_turns t h,left_ne_zero_of_mul (o.critical h).ne'⟩
 have ht:o.dq o.T=0:=by
  have per:Per o.dq o.T:=by
   intro t
   simp only[Orb.dq,o.perq t,o.perU t]
  simpa only[zeroAdd,arcs.start] using per 0
 obtain⟨ha,hB,hi⟩:=chord_inequality
  (V:=λ t↦z.UI t-(1+2*o.q t)*z.qI t)
  hp0 hl (peak_positive arcs) hm0 hm' o.hq o.hdq z.hqI jet.ce turn
  ⟨arcs.start,arcs.peak,ht⟩ (λ t _↦arcs.levels t) arcs.regular
  z.widening (slope_mean o) (cubic_mean motion) rfl rfl (cubic_variation motion jet)
 rcases le_total m (3/2) with h | h
 ·obtain⟨d,hd,root⟩:=posRoot hm hp0
  have he:=low z hb' hp h motion jet hq hp0 s1 hd root
  exact multiplier_slope_negative ⟨_,_,_,_,ha,hB,hd,hi,he⟩
 exact high z hb' hp h upper motion jet arcs hq s1 s2 ha
end NewWeight
end
section
namespace Bsn
open Set Filter Function Topology Metric
abbrev St:=ℝ×ℝ×ℝ
def field (m b:ℝ) (p:St):St:=
 (p.2.1*p.1,p.2.2,b*(1-b)*(m-p.2.1-p.1)-p.2.2)
def Fwd (m b:ℝ) (w:ℝ→St):Prop:=
 ∀t:ℝ,0≤t→HD w (field m b (w t)) t
structure Cy (m b:ℝ) where
 x:Fn
 v:Fn
 a:Fn
 eqs:SC m b b 1 (1-b) x v a
def plane (m b:ℝ):Set (ℝ×ℝ):=Ioi m×ˢ Iio (b*m)
def start (p:ℝ×ℝ):St:=(p.1,0,p.2)
def Cy.state {m b:ℝ}(c:Cy m b) (t:ℝ):St:=(c.x t,c.v t,c.a t)
def Tends {m b:ℝ}(w:ℝ→St) (c:Cy m b):Prop:=
 ∀U:Set St,IsOpen U→ range c.state⊆U→∀ᶠ t in atTop,w t∈U
def Attracts {m b:ℝ}(c:Cy m b):Prop:=
 ∃U:Set St,IsOpen U∧range c.state⊆U∧
  ∀w,Fwd m b w→w 0∈U→Tends w c
lemma fieldLip (m b:ℝ):LLip (field m b):=by
 have hs:ContDiff ℝ 1 (field m b):=by unfold field; fun_prop
 exact hs.locallyLipschitz
lemma Fwd.cont {m b:ℝ}{f:ℝ→St}(hf:Fwd m b f) {T:ℝ}:
  CtOn f (Icc 0 T):=
 λ t ht↦(hf t ht.1).continuousAt.continuousWithinAt
lemma Fwd.shift {m b:ℝ}{f:ℝ→St}(hf:Fwd m b f) {s:ℝ}(hs:0≤s):
  Fwd m b (λ t↦f (t+s)):=
 λ t ht↦(hf _ (addNN ht hs)).comp_add_const t s
lemma Fwd.eq_on {m b:ℝ}{f g:ℝ→St}(hf:Fwd m b f) (hg:Fwd m b g) (he:f 0=g 0):
  ∀t,0≤t→f t=g t:=by
 intro t ht
 let K:=f '' Icc 0 t ∪ g '' Icc 0 t
 have hK:Cpct K:=(ccIcc.image_of_continuousOn hf.cont).union
  (ccIcc.image_of_continuousOn hg.cont)
 obtain⟨_,hL⟩:=LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  (fieldLip m b).locallyLipschitzOn
 exact odeUnique (v:=λ _↦field m b) (s:=λ _↦K)
  (λ _ _↦hL) hf.cont (λ u hu↦(hf u hu.1).hasDerivWithinAt)
  (λ u hu↦Or.inl (mem_image_of_mem f (coInCc hu)))
  hg.cont (λ u hu↦(hg u hu.1).hasDerivWithinAt)
  (λ u hu↦Or.inr (mem_image_of_mem g (coInCc hu))) he
  (show t∈Icc 0 t from⟨ht,leR⟩)
lemma Fwd.uniform {m b:ℝ}{f:ℝ→St}(hf:Fwd m b f) {T ε:ℝ}(_hT:0≤T) (hε:0<ε):
  ∃δ:ℝ,0<δ∧∀g:ℝ→St,Fwd m b g→
   dist (g 0) (f 0)<δ→∀t∈Icc 0 T,dist (g t) (f t)<ε:=by
 obtain⟨M,hM⟩:=ccIcc.exists_bound_of_continuousOn (hf.cont (T:=T))
 let S:Set St:=closedBall 0 (M+ε)
 have hS:Cpct S:=isCompact_closedBall _ _
 obtain⟨K,hK⟩:=LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  (fieldLip m b).locallyLipschitzOn
 refine⟨ε/Real.exp (K*T),divP hε (expP _),?_⟩
 intro g hg hδ t ht
 by_contra! hbad
 let B:=Icc 0 T ∩ (λ t↦dist (g t) (f t)) ⁻¹' Ici ε
 have hB:Cpct B:=
  (ccIcc (a:=(0:ℝ)) (b:=T)).of_isClosed_subset
   ((continuous_dist.comp_continuousOn (hg.cont.prodMk hf.cont)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
   inter_subset_left
 obtain⟨s,⟨hs,hs'⟩,hmin⟩:=hB.exists_isMinOn
  ⟨t,ht,hbad⟩ cOnId
 change ε≤dist (g s) (f s) at hs'
 have hfin (t:ℝ) (ht:t∈Ico 0 s):f t∈S:=by
  apply inCB.mpr
  rw[distZ]
  exact(hM t ⟨ht.1,ht.2.le.trans hs.2⟩).trans (leAddR hε.le)
 have hgin (t:ℝ) (ht:t∈Ico 0 s):g t∈S:=by
  have hsmall:dist (g t) (f t)<ε:=by
   by_contra! hn
   exact ht.2.not_ge (minIff.mp hmin t ⟨⟨ht.1,ht.2.le.trans hs.2⟩,hn⟩)
  apply inCB.mpr
  apply(dist_triangle _ (f t) _).trans
  rw[distZ,add_comm M]
  exact addLe hsmall.le (hM t ⟨ht.1,ht.2.le.trans hs.2⟩)
 have hbound:=dist_le_of_trajectories_ODE_of_mem
  (v:=λ _↦field m b) (s:=λ _↦S) (λ _ _↦hK)
  hg.cont (λ u hu↦(hg u hu.1).hasDerivWithinAt) hgin
  hf.cont (λ u hu↦(hf u hu.1).hasDerivWithinAt) hfin
  leR s ⟨hs.1,leR⟩
 rw[subZ] at hbound
 have cmp:Real.exp (K*s)≤Real.exp (K*T):=
  expLe.mpr (mulLeL hs.2 K.coe_nonneg)
 exact((ltDiv (expP _)).mp hδ).not_ge
  (hs'.trans (hbound.trans (mulLeL cmp dist_nonneg)))
lemma Fwd.near {m b:ℝ}{f:ℝ→St}(hf:Fwd m b f) {T ε:ℝ}(hT:0≤T) (hε:0<ε):
  ∃δ:ℝ,0<δ∧∀g:ℝ→St,Fwd m b g→
   dist (g 0) (f 0)<δ→dist (g T) (f T)<ε:=by
 obtain⟨δ,hδ,h⟩:=hf.uniform hT hε
 exact⟨δ,hδ,λ g hg he↦h g hg he T ⟨hT,leR⟩⟩
namespace Cy
lemma deriv {m b:ℝ}(c:Cy m b) (t:ℝ):HD c.state (field m b (c.state t)) t:=by
 obtain⟨hx,hv,ha⟩:=c.eqs.2.1 t
 apply(hx.prodMk (hv.prodMk ha)).congr_deriv
 simp only[field,state,Prod.mk.injEq,true_and]
 ring
lemma compact {m b:ℝ}(c:Cy m b):Cpct (range c.state):=by
 obtain⟨T,hT,per⟩:=c.eqs.2.2.1
 have hp:Per c.state T:=by
  intro t
  simp only[state,(per t).1,(per t).2.1,(per t).2.2]
 have hc:Cts c.state:=contIff.mpr λ t↦
  (c.deriv t).continuousAt
 rw[←hp.image_Icc hT 0]
 exact ccIcc.image hc
lemma shift_of_meet {m b:ℝ}(c:Cy m b) (d:Cy m b) (h:(range c.state ∩ range d.state).Nonempty):
  ∃τ:ℝ,∀t,c.state t=d.state (t+τ):=by
 obtain⟨p,⟨s,hs⟩,⟨u,hu⟩⟩:=h
 obtain⟨_,hL⟩:=LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
  (c.compact.union d.compact) (fieldLip m b).locallyLipschitzOn
 have he:c.state s=d.state (s+(u-s)):=by
  rw[add_sub_cancel,hs,hu]
 have eq:=ODE_solution_unique_univ (v:=λ _↦field m b)
  (s:=λ _↦range c.state ∪ range d.state)
  (f:=c.state) (g:=λ t↦d.state (t+(u-s))) (λ _↦hL)
  (λ t↦⟨c.deriv t,Or.inl (inRng t)⟩)
  (λ t↦⟨(d.deriv _).comp_add_const t (u-s),Or.inr (inRng _)⟩) he
 exact⟨u-s,λ t↦congrFun eq t⟩
private lemma constant_of_mono {w:Fn}{T:ℝ}(hT:0<T)
  (hp:Per w T) (hw:Monotone w):∀t,w t=w 0:=by
 have h (s t:ℝ):w s≤w t:=by
  obtain⟨r,hr,he⟩:=hp.exists_mem_Ioc hT t s
  rw[he]
  exact hw hr.1.le
 exact λ t↦leAnti (h _ _) (h _ _)
lemma above {m b:ℝ}(c:Cy m b) (hb:0<b) (hb':b<1):∃t:ℝ,m<c.x t:=by
 by_contra! hlow
 obtain⟨hpos,der,⟨T,hT,per⟩,s,t,ne⟩:=c.eqs
 let p:=b*(1-b)
 have hp:0<p:=mulP hb (subP.mpr hb')
 let w:=λ t↦c.a t+c.v t+p*Real.log (c.x t)
 have pw:Per w T:=by
  intro t
  simp only[w,(per t).1,(per t).2.1,(per t).2.2]
 have dw (s:ℝ):HD w (p*(m-c.x s)) s:=by
  obtain⟨hx,hv,ha⟩:=der s
  have hy:HD (λ t↦Real.log (c.x t)) (c.v s) s:=by
   apply(hx.log (hpos s).1.ne').congr_deriv
   exact mulDivR _ (hpos s).1.ne'
  apply((ha.add hv).add (hy.const_mul p)).congr_deriv
  unfold p
  ring
 have hw:=constant_of_mono hT pw (monoD dw
  (λ t↦mulNN hp.le (subNN.mpr (hlow t))))
 have hx (s:ℝ):c.x s=m:=by
  have hd:=dw s
  have hw':w=λ _↦w 0:=funext hw
  rw[hw'] at hd
  exact(subEq.mp ((mulEq.mp
   (hd.unique (dConst s (w 0)))).resolve_left hp.ne')).symm
 have hv (s:ℝ):c.v s=0:=by
  have hd:=(der s).1
  have hx':c.x=λ _↦m:=funext hx
  have hz:HD c.x 0 s:=hx'.symm▸dConst s m
  exact(mulEq.mp (hd.unique hz)).resolve_right (hpos s).1.ne'
 have ha (s:ℝ):c.a s=0:=by
  have hd:=(der s).2.1
  rw[show c.v=λ _↦0 from funext hv] at hd
  exact hd.unique (dConst s 0)
 simp only[hx,hv,ha,ne_eq,not_true_eq_false,or_self] at ne
lemma meets_plane {m b:ℝ}(c:Cy m b) (hb:0<b) (hb':b<1):
  ∃p∈plane m b,∃s:ℝ,c.state s=start p:=by
 obtain⟨t,ht⟩:=c.above hb hb'
 obtain⟨T,hT,per⟩:=c.eqs.2.2.1
 have hp:Per c.x T:=λ t↦(per t).1
 have hx:Cts c.x:=contIff.mpr λ t↦
  (c.eqs.2.1 t).1.continuousAt
 obtain⟨s,_,hs⟩:=ccIcc.exists_isMaxOn
  (nonempty_Icc.mpr (leAddR hT.le:(0:ℝ)≤0+T)) hx.continuousOn
 have top (t:ℝ):c.x t≤c.x s:=by
  obtain⟨r,hr,he⟩:=hp.exists_mem_Ioc hT t 0
  rw[he]
  exact maxIff.mp hs r ⟨hr.1.le,hr.2⟩
 have hlocal:LMax c.x s:=Filter.Eventually.of_forall top
 have hz:=(mulEq.mp (hlocal.hasDerivAt_eq_zero (c.eqs.2.1 s).1)).resolve_right
  (c.eqs.1 s).1.ne'
 have ha:=(c.eqs.1 s).2.2
 rw[hz,subZ] at ha
 exact⟨(c.x s,c.a s),⟨ht.trans_le (top t),ha⟩,s,by simp[state,start,hz]⟩
end Cy
def basin {m b:ℝ}(c:Cy m b):Set (ℝ×ℝ):=
 {p | p∈plane m b∧∃w,Fwd m b w∧w 0=start p∧Tends w c}
lemma represented {m b:ℝ}(c:Cy m b) (hb:0<b) (hb':b<1):
  (plane m b ∩ basin c).Nonempty:=by
 obtain⟨p,hp,s,hs⟩:=c.meets_plane hb hb'
 refine⟨p,hp,hp,λ t↦c.state (t+s),?_,?_,?_⟩
 ·exact λ t _↦(c.deriv _).comp_add_const t s
 ·simpa only[zeroAdd] using hs
 ·exact λ _ _ hU↦Eventually.of_forall (λ t↦hU (inRng _))
lemma intersection {m b:ℝ}{c d:Cy m b}(h:(basin c ∩ basin d).Nonempty):
  (range c.state ∩ range d.state).Nonempty:=by
 obtain⟨_,⟨_,f,hf,hf0,cf⟩,_,g,hg,hg0,cg⟩:=h
 have he:=hf.eq_on hg (hf0.trans hg0.symm)
 by_contra hn
 obtain⟨U,V,hU,hV,hc,hd,hdis⟩:=normal_separation c.compact.isClosed d.compact.isClosed
  (not_not.mp (not_disjoint_iff_nonempty_inter.not.mpr hn))
 obtain⟨t,⟨ht,ht'⟩,ht0⟩:=(((cf U hU hc).and (cg V hV hd)).and
  (evGE (0:ℝ))).exists
 rw[←he t ht0] at ht'
 exact Set.disjoint_left.mp hdis ht ht'
lemma equal_image {m b:ℝ}{c d:Cy m b}(h:(basin c ∩ basin d).Nonempty):
  range c.state=range d.state:=by
 obtain⟨τ,hτ⟩:=c.shift_of_meet d (intersection h)
 ext p
 constructor
 ·rintro⟨s,rfl⟩
  exact⟨s+τ,(hτ s).symm⟩
 ·rintro⟨s,rfl⟩
  exact⟨s-τ,by rw[hτ,subAdd]⟩
lemma open_basin_of_cover {m b:ℝ}
  (cover:∀p∈plane m b,∃(w:ℝ→St) (c:Cy m b),
   Fwd m b w∧w 0=start p∧Tends w c)
  (c:Cy m b) (ha:Attracts c):
  IsOpen (basin c):=by
 obtain⟨U,hU,hc,hat⟩:=ha
 rw[isOpen_iff_mem_nhds]
 rintro p ⟨hp,f,hf,hf0,cf⟩
 obtain⟨T,hfT,hT⟩:=((cf U hU hc).and (evGE (0:ℝ))).exists
 obtain⟨ε,hε,hin⟩:=Metric.isOpen_iff.mp hU _ hfT
 obtain⟨δ,hδ,hclose⟩:=hf.near hT hε
 have hplane:IsOpen (plane m b):=isOpen_Ioi.prod isOpen_Iio
 have hstart:Cts start:=
  cFst.prodMk (cConst.prodMk cSnd)
 have hsmall:∀ᶠ q in 𝓝 p,start q∈ball (f 0) δ:=
  hstart.continuousAt (by rw[hf0]; exact ball_mem_nhds _ hδ)
 filter_upwards[hplane.mem_nhds hp,hsmall] with q hq hnear
 obtain⟨g,_,hg,hg0,_⟩:=cover q hq
 have hgT:g T∈U:=hin (hclose g hg (by rw[hg0]; exact mem_ball.mp hnear))
 have htends:=hat _ (hg.shift hT) (by simpa using hgT)
 refine⟨hq,g,hg,hg0,?_⟩
 intro V hV hv
 obtain⟨s,hs⟩:=eventually_atTop.mp (htends V hV hv)
 apply eventually_atTop.mpr
 refine⟨s+T,λ t ht↦?_⟩
 simpa only[subAdd] using hs (t-T) (le_sub_iff_add_le.mpr ht)
lemma reduced_of_cover {m b:ℝ}(hb:0<b) (hb':b<1)
  (cover:∀p∈plane m b,∃(w:ℝ→St) (c:Cy m b),
   Fwd m b w∧w 0=start p∧Tends w c)
  (attracts:∀c:Cy m b,Attracts c):Reduced m b:=by
 have op (c:Cy m b):IsOpen (basin c):=open_basin_of_cover cover c (attracts c)
 obtain⟨_,c,_⟩:=cover (m+1,b*m-1) ⟨lt_add_one m,sub_lt_self (b*m) one_pos⟩
 let V:=⋃ d:Cy m b,⋃ (_:range c.state≠range d.state),basin d
 have hV:IsOpen V:=isOpen_iUnion λ d↦isOpen_iUnion λ _↦op d
 have hdis:Disjoint (basin c) V:=by
  apply Set.disjoint_left.mpr
  intro p hp hv
  obtain⟨d,hd⟩:=mem_iUnion.mp hv
  obtain⟨hne,hd'⟩:=mem_iUnion.mp hd
  exact hne (equal_image ⟨p,hp,hd'⟩)
 have cover:plane m b⊆basin c ∪ V:=by
  intro p hp
  obtain⟨w,d,hw,hw0,hd⟩:=cover p hp
  by_cases eq:range c.state=range d.state
  ·exact Or.inl ⟨hp,w,hw,hw0,λ U hU hu↦hd U hU (eq▸hu)⟩
  ·exact Or.inr (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨eq,hp,w,hw,hw0,hd⟩⟩)
 have hcon:IsPreconnected (plane m b):=isPreconnected_Ioi.prod isPreconnected_Iio
 have hall:=hcon.subset_left_of_subset_union (op c) hV hdis cover (represented c hb hb')
 refine⟨c.x,c.v,c.a,c.eqs,?_⟩
 intro x v a hx
 let d:Cy m b:=⟨x,v,a,hx⟩
 obtain⟨p,hp,hp'⟩:=represented d hb hb'
 obtain⟨τ,hτ⟩:=d.shift_of_meet c (intersection ⟨p,hp',hall hp⟩)
 exact⟨τ,λ t↦by simpa only[Cy.state,d,Prod.mk.injEq] using hτ t⟩
end Bsn
end
section
namespace Bsn
open Set Filter Function Topology Metric
abbrev Sec:=ℝ×ℝ
structure RChart {m b:ℝ}(c:Cy m b) (r:ℝ) where
 σ:Sec→St
 F:St→Sec
 center:ℝ
 at_center:σ 0=c.state center
 fixed:F (σ 0)=0
 section_cont:CtAt σ 0
 hit_cont:CtAt F (σ 0)
 τ:ℝ
 T:ℝ
 lower:0<τ
 upper:τ≤T
 hit:∀ᶠ p in 𝓝 (σ 0),∀w,Fwd m b w→w 0=p→
  ∃t∈Icc τ T,w t=σ (F p)
 A:Sec→L[ℝ] Sec
 deriv:HFD (F∘σ) A 0
 q:ℝ
 hr:0< r
 hq:q≤r
 determinant:0<q*r
 diagonal:∀y:Sec,A y=(r*y.1,q*y.2)
lemma unshift {m b:ℝ}{c:Cy m b}{w:ℝ→St}{t:ℝ}(h:Tends (λ s↦w (s+t)) c):Tends w c:=by
 intro U ho hu
 obtain⟨s,hs⟩:=eventually_atTop.mp (h U ho hu)
 refine eventually_atTop.mpr ⟨s+t,λ u hu'↦?_⟩
 simpa only[subAdd] using hs (u-t) (le_sub_iff_add_le.mpr hu')
namespace RChart
lemma linear_bound {m b r:ℝ}{c:Cy m b}(H:RChart c r) (y:Sec):‖H.A y‖≤r*‖y‖:=by
 have hq:0<H.q:=pos_of_mul_pos_left H.determinant H.hr.le
 rw[H.diagonal,Prod.norm_def]
 simp only[norm_mul,Real.norm_eq_abs,abs_of_pos H.hr,abs_of_pos hq]
 exact max_le (mulLeL (norm_fst_le y) H.hr.le)
  (mulLe H.hq (norm_snd_le y) (absNN y.2) H.hr.le)
lemma ball_step {m b r:ℝ}{c:Cy m b}(H:RChart c r) (hr:r<1):
  ∃k δ:ℝ,(0<k∧k<1)∧0<δ∧
   ∀y:Sec,‖y‖<δ→
    ‖H.F (H.σ y)‖≤k*‖y‖∧
    ∀w,Fwd m b w→w 0=H.σ y→
     ∃t∈Icc H.τ H.T,w t=H.σ (H.F (H.σ y)):=by
 obtain⟨k,hk,hk'⟩:=exists_between hr
 have he:=H.deriv.isLittleO.def (subP.mpr hk)
 have hit:=H.section_cont.eventually H.hit
 obtain⟨δ,hδ,ha⟩:=Metric.eventually_nhds_iff_ball.mp (he.and hit)
 refine⟨k,δ,⟨H.hr.trans hk,hk'⟩,hδ,?_⟩
 intro y hy
 obtain⟨herr,hhit⟩:=ha y (by simpa only[mem_ball,distZ] using hy)
 simp only[Function.comp_apply,H.fixed,subZ] at herr
 refine⟨?_,hhit⟩
 have hi:=norm_add_le (H.F (H.σ y)-H.A y) (H.A y)
 rw[subAdd] at hi
 exact hi.trans ((addLe herr (H.linear_bound y)).trans (by ring_nf; exact leR))
lemma finTime {m b r:ℝ}{c:Cy m b}(H:RChart c r) {U:Set St}(ho:IsOpen U) (hu:range c.state⊆U):
  ∃ε:ℝ,0<ε∧∀y:Sec,‖y‖<ε→∀w,Fwd m b w→
   w 0=H.σ y→∀t∈Icc 0 H.T,w t∈U:=by
 obtain⟨d,hd,hsub⟩:=c.compact.exists_thickening_subset_open ho hu
 let f:=λ t↦c.state (t+H.center)
 have hf:Fwd m b f:=λ t _↦(c.deriv _).comp_add_const _ _
 obtain⟨δ,hδ,hclose⟩:=hf.uniform (H.lower.le.trans H.upper) hd
 obtain⟨ε,hε,he⟩:=Metric.continuousAt_iff.mp H.section_cont δ hδ
 refine⟨ε,hε,?_⟩
 intro y hy w hw hw0 t ht
 apply hsub
 apply mem_thickening_iff.mpr
 refine⟨f t,inRng _,hclose w hw ?_ t ht⟩
 rw[hw0,show f 0=H.σ 0 by simp[f,H.at_center]]
 exact he (by simpa using hy)
lemma tends_section {m b r:ℝ}{c:Cy m b}(H:RChart c r) (hr:r<1):
  ∀ᶠ y in 𝓝 (0:Sec),∀w,Fwd m b w→w 0=H.σ y→Tends w c:=by
 obtain⟨k,δ,⟨hk,hk'⟩,hδ,step⟩:=H.ball_step hr
 filter_upwards[ball_mem_nhds (0:Sec) hδ] with y hy
 rw[mem_ball,distZ] at hy
 intro w hw hw0 U ho hu
 obtain⟨ε,hε,small⟩:=H.finTime ho hu
 have stay (n:ℕ):∀z:Sec,‖z‖<δ→‖z‖<ε→
   ∀f,Fwd m b f→f 0=H.σ z→
   ∀t∈Icc 0 (n*H.τ),f t∈U:=by
  induction n with
  | zero=>
   intro z _ hz f hf he t ht
   exact small z hz f hf he t ⟨ht.1,ht.2.trans (by simpa using H.lower.le.trans H.upper)⟩
  | succ n ih=>
   intro z hz hz' f hf he t ht
   obtain⟨shrink,hit⟩:=step z hz
   obtain⟨u,⟨hτ,hT⟩,hu⟩:=hit f hf he
   by_cases htu:t≤u
   ·exact small z hz' f hf he t ⟨ht.1,htu.trans hT⟩
   have le:=shrink.trans (mulLeOneL (norm_nonneg _) hk'.le)
   have hb:t-u≤(n:ℝ)*H.τ:=by
    have h:=ht.2
    rw[Nat.cast_succ] at h
    linarith only[h,hτ]
   have hf':=hf.shift (H.lower.le.trans hτ)
   simpa only[subAdd] using ih _ (le.trans_lt hz) (le.trans_lt hz') _
    hf' (by simpa using hu) (t-u) ⟨subNN.mpr (le_of_not_ge htu),hb⟩
 have iter (n:ℕ):∃(u:ℝ) (z:Sec),0≤u∧w u=H.σ z∧
   ‖z‖<δ∧‖z‖<k^n*δ:=by
  induction n with
  | zero=>exact⟨0,y,leR,hw0,hy,by simpa using hy⟩
  | succ n ih=>
   obtain⟨s,z,hs,hz,hd,hkz⟩:=ih
   obtain⟨shrink,hit⟩:=step z hd
   obtain⟨u,⟨hτ,_⟩,hu⟩:=hit _ (hw.shift hs) (by simpa using hz)
   refine⟨u+s,_,addNN (H.lower.le.trans hτ) hs,hu,
    (shrink.trans (mulLeOneL (norm_nonneg _) hk'.le)).trans_lt hd,?_⟩
   rw[pow_succ',mulA]
   exact shrink.trans_lt (mulLtL hkz hk)
 obtain⟨N,hN⟩:=exists_pow_lt_of_lt_one (divP hε hδ) hk'
 obtain⟨s,z,hs,hz,hd,hkz⟩:=iter N
 have hz':=hkz.trans ((ltDiv hδ).mp hN)
 filter_upwards[evGE s] with t ht
 obtain⟨n,hn⟩:=exists_nat_gt ((t-s)/H.τ)
 simpa only[subAdd] using stay n z hd hz' _ (hw.shift hs)
  (by simpa using hz) (t-s) ⟨subNN.mpr ht,((divLt H.lower).mp hn).le⟩
lemma tends_center {m b r:ℝ}{c:Cy m b}(H:RChart c r) (hr:r<1):
  ∀ᶠ p in 𝓝 (H.σ 0),∀w,Fwd m b w→w 0=p→Tends w c:=by
 have hs:=H.tends_section hr
 rw[←H.fixed] at hs
 filter_upwards[H.hit,H.hit_cont.eventually hs] with p hp hstep
 intro w hw hw0
 obtain⟨t,ht,h⟩:=hp w hw hw0
 exact unshift (hstep _ (hw.shift (H.lower.le.trans ht.1)) (by simpa using h))
lemma attracts {m b r:ℝ}{c:Cy m b}(H:RChart c r) (hr:r<1):Attracts c:=by
 let A:Set St:={p | ∀w,Fwd m b w→w 0=p→Tends w c}
 have hA:A∈𝓝 (H.σ 0):=H.tends_center hr
 obtain⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp hA
 refine⟨interior A,isOpen_interior,?_,λ w hw h↦intSub h w hw rfl⟩
 rintro _ ⟨s,rfl⟩
 obtain⟨T,hT,per⟩:=c.eqs.2.2.1
 have hp:Per c.state T:=by
  intro t
  simp only[Cy.state,(per t).1,(per t).2.1,(per t).2.2]
 obtain⟨u,hu,he⟩:=hp.exists_mem_Ioc hT H.center s
 let f:=λ t↦c.state (t+s)
 have hf:Fwd m b f:=λ t _↦(c.deriv _).comp_add_const _ _
 have htime:=subP.mpr hu.1
 obtain⟨δ,hδ,hclose⟩:=hf.near htime.le hε
 apply mem_interior_iff_mem_nhds.mpr
 apply Metric.mem_nhds_iff.mpr
 refine⟨δ,hδ,?_⟩
 intro p hnear w hw hw0
 have close:=hclose w hw (by simpa[f,hw0] using mem_ball.mp hnear)
 have hw':w (u-s)∈A:=by
  apply hball
  rw[mem_ball,H.at_center,he]
  simpa[f] using close
 exact unshift (hw' _ (hw.shift htime.le) (by simp))
end RChart
end Bsn
end
section
namespace Bsn
open Set Filter Function Topology
structure FJet {m b:ℝ}(c:Cy m b) (r:ℝ) where
 T:ℝ
 posT:0<T
 period:c.state T=c.state 0
 φ:St×ℝ→St
 solves:∀ᶠ p in 𝓝 (c.state 0),
  Fwd m b (λ t↦φ (p,t))∧φ (p,0)=p
 D:St×ℝ→L[ℝ] St
 deriv:HSFD φ D (c.state 0,T)
 e:St ≃L[ℝ] Sec×ℝ
 tanV:e (field m b (c.state 0))=(0,1)
 q:ℝ
 hr:0< r
 hq:q≤r
 determinant:0<q*r
 transverse:∀y:Sec,(e (D (e.symm (y,0),0))).1=(r*y.1,q*y.2)
namespace FJet
lemma value {m b r:ℝ}{c:Cy m b}(H:FJet c r):H.φ (c.state 0,H.T)=c.state 0:=by
 obtain⟨sol,ini⟩:=H.solves.self_of_nhds
 have hc:Fwd m b c.state:=λ t _↦c.deriv t
 exact(sol.eq_on hc ini H.T H.posT.le).trans H.period
lemma time_column {m b r:ℝ}{c:Cy m b}(H:FJet c r) (t:ℝ):H.e (H.D (0,t))=(0,t):=by
 have hv:=H.deriv.hasFDerivAt.comp_hasDerivAt_of_eq H.T
  ((dConst H.T (c.state 0)).prodMk (dId H.T)) rfl
 have hv':=H.solves.self_of_nhds.1 H.T H.posT.le
 have ht:H.D (0,1)=field m b (c.state 0):=(hv.unique hv').trans
  (argEq (field m b) H.value)
 calc
  _=H.e (H.D (t•((0,1):St×ℝ))):=by simp
  _=_:=by rw[mapSm,mapSm,ht,H.tanV]; simp
def moving {m b r:ℝ}{c:Cy m b}(H:FJet c r) (z:St×ℝ):Sec×ℝ:=H.e (H.φ z-c.state 0)
def linear {m b r:ℝ}{c:Cy m b}(H:FJet c r):=H.e.toContinuousLinearMap∘L H.D
lemma d_moving {m b r:ℝ}{c:Cy m b}(H:FJet c r):HSFD H.moving H.linear (c.state 0,H.T):=
 H.e.hasStrictFDerivAt.comp _ (H.deriv.sub_const (c.state 0))
lemma moving_base {m b r:ℝ}{c:Cy m b}(H:FJet c r):H.moving (c.state 0,H.T)=0:=by
 simp only[moving,H.value,sub_self,map_zero]
lemma hit_time {m b r:ℝ}{c:Cy m b}(H:FJet c r):∃(u:St→ℝ) (u':St→L[ℝ] ℝ),
  u (c.state 0)=H.T∧HFD u u' (c.state 0)∧
   ∀ᶠ p in 𝓝 (c.state 0),(H.moving (p,u p)).2=0:=by
 let A:=ContinuousLinearMap.snd ℝ Sec ℝ∘L H.linear
 have hi:(A∘L .inr ℝ St ℝ).IsInvertible:=by
  refine⟨ContinuousLinearEquiv.refl ℝ ℝ,?_⟩
  apply ContinuousLinearMap.ext
  intro t
  exact(argEq Prod.snd (H.time_column t)).symm
 have h:HSFD (λ z↦(H.moving z).2) A (c.state 0,H.T):=
  H.d_moving.snd
 refine⟨h.implicitFunctionOfProdDomain hi,_,
  (h.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.mp rfl,
  (h.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt,?_⟩
 filter_upwards[h.eventually_apply_implicitFunctionOfProdDomain hi] with p hp
 exact hp.trans (argEq Prod.snd H.moving_base)
def sectionAt {m b r:ℝ}{c:Cy m b}(H:FJet c r) (y:Sec):St:=H.e.symm (y,0)+c.state 0
def L {m b r:ℝ}{c:Cy m b}(H:FJet c r):Sec→L[ℝ] St:=H.e.symm.toContinuousLinearMap∘L .inl ℝ Sec ℝ
lemma d_section {m b r:ℝ}{c:Cy m b}(H:FJet c r):HFD H.sectionAt H.L 0:=
 (H.e.symm.hasFDerivAt.comp _ (hasFDerivAt_prodMk_left (0:Sec) (0:ℝ))).add_const _
lemma center {m b r:ℝ}{c:Cy m b}(H:FJet c r):H.sectionAt 0=c.state 0:=by
 change H.e.symm 0+c.state 0=_
 rw[map_zero,zeroAdd]
lemma readout {m b r:ℝ}{c:Cy m b}(H:FJet c r) {p:St}{t:ℝ}(h:(H.moving (p,t)).2=0):
  H.φ (p,t)=H.sectionAt (H.moving (p,t)).1:=by
 unfold sectionAt
 rw[show((H.moving (p,t)).1,(0:ℝ))=H.moving (p,t) from Prod.ext rfl h.symm]
 simp only[moving,ContinuousLinearEquiv.symm_apply_apply,subAdd]
lemma transverse_linear {m b r:ℝ}{c:Cy m b}(H:FJet c r) (y:Sec) (t:ℝ):
  (H.linear (H.L y,t)).1=(r*y.1,H.q*y.2):=by
 change(H.e (H.D (H.e.symm (y,0),t))).1=_
 rw[show(H.e.symm (y,0),t)=(H.e.symm (y,0),(0:ℝ))+((0:St),t) by simp,
  map_add,map_add,H.time_column,Prod.fst_add,addZ]
 exact H.transverse y
lemma chart {m b r:ℝ}{c:Cy m b}(H:FJet c r):Nonempty (RChart c r):=by
 obtain⟨u,u',hu,hdu,zero⟩:=H.hit_time
 let F:=λ p↦(H.moving (p,u p)).1
 let B:=(ContinuousLinearMap.fst ℝ Sec ℝ∘L H.linear)∘L
  ((ContinuousLinearMap.id ℝ St).prod u')
 have hf:HFD F B (c.state 0):=by
  have h:HFD (λ z↦(H.moving z).1)
    (ContinuousLinearMap.fst ℝ Sec ℝ∘L H.linear) (c.state 0,u (c.state 0)):=by
   rw[hu]
   exact H.d_moving.hasFDerivAt.fst
  exact h.comp (f:=λ x↦(x,u x)) (c.state 0) ((hasFDerivAt_id _).prodMk hdu)
 have hf':HFD F B (H.sectionAt 0):=by rw[H.center]; exact hf
 have hT:=H.posT
 refine⟨⟨H.sectionAt,F,0,H.center,?_,H.d_section.continuousAt,hf'.continuousAt,
  H.T/2,H.T+H.T,by linarith,by linarith,?_,B∘L H.L,hf'.comp _ H.d_section,
  H.q,H.hr,H.hq,H.determinant,?_⟩⟩
 ·unfold F
  rw[H.center,hu,H.moving_base]
  rfl
 ·rw[H.center]
  have htime:∀ᶠ p in 𝓝 (c.state 0),u p∈Ioo (H.T/2) (H.T+H.T):=
   hdu.continuousAt.tendsto.eventually (Ioo_mem_nhds
    (by rw[hu]; linarith) (by rw[hu]; linarith))
  filter_upwards[htime,zero,H.solves] with p ht hz hp
  intro w hw hw0
  refine⟨u p,⟨ht.1.le,ht.2.le⟩,?_⟩
  have hpos:0≤u p:=((half_pos hT).trans ht.1).le
  exact(hw.eq_on hp.1 (hw0.trans hp.2.symm) _ hpos).trans (H.readout hz)
 ·intro y
  exact H.transverse_linear y (u' (H.L y))
end FJet
end Bsn
end
section
namespace Bsn
open Set Filter Function Topology
namespace Trv
def block (a b c d:ℝ) (y:Sec):Sec:=
 (a*y.1+b*y.2,c*y.1+d*y.2)
def form (a b c d:ℝ):Sec→ₗ[ℝ] Sec where
 toFun:=block a b c d
 map_add':=by
  intro x y
  simp only[block,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)
 map_smul':=by
  intro t x
  apply Prod.ext<;>simp[block]<;>ring
lemma invertible {a b c d:ℝ}(hne:a*d-b*c≠0):
  Injective (form a b c d):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro y h
 change(a*y.1+b*y.2,c*y.1+d*y.2)=((0,0):Sec) at h
 obtain⟨h₁,h₂⟩:=Prod.mk.inj h
 apply Prod.ext
 ·change y.1=0
  apply(mulEq.mp (show(a*d-b*c)*y.1=0 from ?_)).resolve_left hne
  linear_combination d*h₁-b*h₂
 ·change y.2=0
  apply(mulEq.mp (show(a*d-b*c)*y.2=0 from ?_)).resolve_left hne
  linear_combination a*h₂-c*h₁
lemma cyclic {a b c d r q:ℝ}(htr:a+d=r+q) (hdet:a*d-b*c=r*q)
  (hlt:q< r):
  ∃i j:ℝ,i*(i*b+j*d)-j*(i*a+j*c)≠0:=by
 by_cases hb:b=0
 ·by_cases hc:c=0
  ·refine⟨1,1,?_⟩
   rw[hb,hc]
   rw[hb] at hdet
   simp only[oneM,zeroAdd,addZ]
   intro eq
   have hd:=subEq.mp eq
   have hn:0<(r-q)^2:=sq_pos_of_pos (subP.mpr hlt)
   have hz:(r-q)^2=0:=by
    linear_combination-(a+d+r+q)*htr+4*hdet+(d-a)*hd
   exact hn.ne' hz
  ·exact⟨0,1,by simpa using hc⟩
 ·exact⟨1,0,by simpa using hb⟩
lemma diag2 {a b c d r q:ℝ}(htr:a+d=r+q)
  (hdet:a*d-b*c=r*q) (hlt:q< r):
  ∃e:Sec ≃L[ℝ] Sec,∀y:Sec,
   e (block a b c d y)=(r*(e y).1,q*(e y).2):=by
 obtain⟨i,j,hn⟩:=cyclic htr hdet hlt
 let A:=i*a+j*c
 let B:=i*b+j*d
 have hn':(A-i*q)*(B-j*r)-(B-j*q)*(A-i*r)≠0:=by
  have he:(A-i*q)*(B-j*r)-(B-j*q)*(A-i*r)=(r-q)*(i*B-j*A):=by ring
  rw[he]
  exact mul_ne_zero (subP.mpr hlt).ne' hn
 let e:=(LinearEquiv.ofInjectiveEndo _ (invertible hn')).toContinuousLinearEquiv
 refine⟨e,?_⟩
 intro y
 let M:=block (A-i*q) (B-j*q) (A-i*r) (B-j*r)
 change M (block a b c d y)=(r*(M y).1,q*(M y).2)
 apply Prod.ext
 ·simp only[M,A,B,block]
  linear_combination ((i*a+j*c)*y.1+(i*b+j*d)*y.2)*htr-(i*y.1+j*y.2)*hdet
 ·simp only[M,A,B,block]
  linear_combination ((i*a+j*c)*y.1+(i*b+j*d)*y.2)*htr-(i*y.1+j*y.2)*hdet
end Trv
structure SJet {m b:ℝ}(c:Cy m b) (r:ℝ) where
 T:ℝ
 posT:0<T
 period:c.state T=c.state 0
 φ:St×ℝ→St
 solves:∀ᶠ p in 𝓝 (c.state 0),
  Fwd m b (λ t↦φ (p,t))∧φ (p,0)=p
 D:St×ℝ→L[ℝ] St
 deriv:HSFD φ D (c.state 0,T)
 e:St ≃L[ℝ] Sec×ℝ
 tanV:e (field m b (c.state 0))=(0,1)
 A:ℝ
 B:ℝ
 C:ℝ
 D₀:ℝ
 transverse:∀y:Sec,(e (D (e.symm (y,0),0))).1=Trv.block A B C D₀ y
 hr:0< r
 determinant:0<A*D₀-B*C
 root:r^2-(A+D₀)*r+(A*D₀-B*C)=0
 larger:A+D₀<2*r
namespace SJet
lemma toFlowJet {m b r:ℝ}{c:Cy m b}(s:SJet c r):Nonempty (FJet c r):=by
 let q:=s.A+s.D₀-r
 have hq:q< r:=by unfold q; linarith only[s.larger]
 have hdet:s.A*s.D₀-s.B*s.C=r*q:=by
  unfold q
  linear_combination s.root
 obtain⟨e,he⟩:=Trv.diag2 (show s.A+s.D₀=r+q by unfold q; ring)
  hdet hq
 let E:=s.e.trans (e.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
 refine⟨⟨s.T,s.posT,s.period,s.φ,s.solves,s.D,s.deriv,E,?_,q,s.hr,hq.le,?_,?_⟩⟩
 ·simp[E,s.tanV]
 ·rw[mulC,←hdet]
  exact s.determinant
 ·intro y
  have hy:E.symm (y,0)=s.e.symm (e.symm y,0):=by
   apply E.injective
   simp[E]
  rw[hy]
  change e (s.e (s.D (s.e.symm (e.symm y,0),0))).1=_
  rw[s.transverse,he,e.apply_symm_apply]
end SJet
end Bsn
end
section
namespace Sh
open Function Set Filter MeasureTheory
structure Crest (b m:ℝ) where
 X:Fn
 Y:Fn
 Z:Fn
 T:ℝ
 posT:0<T
 px:Per X T
 py:Per Y T
 pz:Per Z T
 x:∀t,0<X t
 y:∀t,0<Y t
 z:∀t,0<Z t
 dx:∀t,HD X (X t*(m-Y t)) t
 dy:∀t,HD Y (b*(Z t-Y t)) t
 dz:∀t,HD Z ((1-b)*(X t-Z t)) t
 peak:∀t,X t≤X 0
 start:Y 0=m
 down:m≤Z 0
 moves:∃t,m-Y t≠0
def cap (b:ℝ):ℝ:=1584/(b*(1-b))
private lemma periodic_max {w d:Fn}{T:ℝ}(ht:0<T)
  (per:Per w T) (der:∀t,HD w (d t) t):
  ∃u,d u=0∧∀t,w t≤w u:=by
 have cont:Cts w:=contIff.mpr λ t↦(der t).continuousAt
 obtain⟨s,_,hs⟩:=ccIcc.exists_isMaxOn
  (Set.nonempty_Icc.mpr (leAddR ht.le:(0:ℝ)≤0+T)) cont.continuousOn
 have maxi:∀t,w t≤w s:=by
  intro t
  have him:w t∈w '' Set.Icc 0 (0+T):=by
   rw[per.image_Icc ht]
   exact inRng t
  obtain⟨u,hu,he⟩:=him
  exact he▸(maxIff.mp hs u hu)
 have localmax:LMax w s:=Filter.Eventually.of_forall maxi
 exact⟨s,localmax.hasDerivAt_eq_zero (der s),maxi⟩
private lemma barrier {f g:Fn}{T c:ℝ}(ht:0<T) (hc:0<c)
  (per:Per f T) (der:∀t,HD f (c*(g t-f t)) t)
  (hg:∀t,0<g t) (t:ℝ):0<f t:=by
 obtain⟨s,hs,h⟩:=periodic_max ht (w:=λ x↦-f x) (λ x↦argEq Neg.neg (per x)) (λ x↦(der x).neg)
 have he:=subEq.mp ((mulEq.mp (neg_eq_zero.mp hs)).resolve_left hc.ne')
 linarith only[he,hg s,h t]
namespace Crest
lemma upper {b m:ℝ}(o:Crest b m) (hb:0<b) (hb':b<1) (hm:m≤11):
  m≤o.X 0∧∀t,o.X t≤cap b∧o.Y t≤cap b∧o.Z t≤cap b:=by
 let c:=1-b
 have hc:0<c:=subP.mpr hb'
 let f:=λ t↦(c+11)*o.Z t-c*o.X t
 let h:=λ t↦o.X t*(11-m+o.Y t)
 have hf:Per f o.T:=by intro t; simp only[f,o.px t,o.pz t]
 have df (t:ℝ):HD f (c*(h t-f t)) t:=by
  apply(((o.dz t).const_mul (c+11)).sub ((o.dx t).const_mul c)).congr_deriv
  unfold h f c
  ring
 have hp (t:ℝ):0<h t:=mulP (o.x t) (add_pos_of_nonneg_of_pos (subNN.mpr hm) (o.y t))
 have pf:=barrier o.posT hc hf df hp
 let g:=λ t↦(b+11)*(c+11)*o.Y t-b*c*o.X t
 let k:=λ t↦(b+11)*f t+c*h t
 have hg:Per g o.T:=by intro t; simp only[g,o.px t,o.py t]
 have dg (t:ℝ):HD g (b*(k t-g t)) t:=by
  apply(((o.dy t).const_mul ((b+11)*(c+11))).sub ((o.dx t).const_mul (b*c))).congr_deriv
  unfold g k f h
  ring
 have hk (t:ℝ):0<k t:=add_pos (mulP (by positivity) (pf t)) (mulP hc (hp t))
 have hg0:=subP.mp (barrier o.posT hb hg dg hk 0)
 rw[o.start] at hg0
 have hC:o.X 0≤cap b:=by
  apply(leDiv (mulP hb hc)).mpr
  have h1:(b+11)*(c+11)≤(12:ℝ)*12:=mulLe (by linarith only[hb'])
   (by unfold c; linarith only[hb]) (by positivity) (by norm_num)
  have h2:=mulLe h1 hm (o.start▸(o.y 0).le) (by norm_num)
  linarith only[hg0,h2]
 obtain⟨s,hs,hs'⟩:=periodic_max o.posT o.pz o.dz
 have hz (t:ℝ):o.Z t≤o.X 0:=
  (hs' t).trans ((subEq.mp ((mulEq.mp hs).resolve_left hc.ne')).symm.le.trans (o.peak s))
 obtain⟨u,hu,hu'⟩:=periodic_max o.posT o.py o.dy
 have hy (t:ℝ):o.Y t≤o.X 0:=
  (hu' t).trans ((subEq.mp ((mulEq.mp hu).resolve_left hb.ne')).symm.le.trans (hz u))
 exact⟨o.down.trans (hz 0),λ t↦⟨(o.peak t).trans hC,(hy t).trans hC,(hz t).trans hC⟩⟩
def v {b m:ℝ}(o:Crest b m) (t:ℝ):=m-o.Y t
def a {b m:ℝ}(o:Crest b m) (t:ℝ):=b*(o.Y t-o.Z t)
lemma pv {b m:ℝ}(o:Crest b m):Per o.v o.T:=by intro t; simp only[v,o.py t]
lemma pa {b m:ℝ}(o:Crest b m):Per o.a o.T:=by intro t; simp only[a,o.py t,o.pz t]
lemma dv {b m:ℝ}(o:Crest b m) (t:ℝ):HD o.v (o.a t) t:=by
 apply((o.dy t).const_sub m).congr_deriv
 unfold a
 ring
lemma da {b m:ℝ}(o:Crest b m) (t:ℝ):
  HD o.a (-o.a t-b*(1-b)*(o.v t+o.X t-m)) t:=by
 apply(((o.dy t).sub (o.dz t)).const_mul b).congr_deriv
 unfold a v
 ring
lemma witness {b m:ℝ}(o:Crest b m) (hb:0<b) (hb':b<1):∃s∈Icc 0 o.T,o.X s≤1:=by
 let p:=b*(1-b)
 let f:=λ t↦o.v t*o.a t+o.v t^2/2+p*(o.X t-m*Real.log (o.X t))
  +o.a t^2/2+p*o.v t^2/2+p*(o.X t-m)*o.v t
 have pf:Per f o.T:=by intro t; simp only[f,o.pv t,o.pa t,o.px t]
 have df (t:ℝ):HD f (p*(o.X t-1)*o.v t^2) t:=by
  have dx:HD o.X (o.X t*o.v t) t:=o.dx t
  have dl:HD (λ s↦Real.log (o.X s)) (o.v t) t:=by
   apply(dx.log (o.x t).ne').congr_deriv
   exact mulDivL _ (o.x t).ne'
  have dv:=o.dv t
  have da:=o.da t
  apply((((((dv.mul da).add ((dv.pow 2).div_const 2)).add
   ((dx.sub (dl.const_mul m)).const_mul p)).add ((da.pow 2).div_const 2)).add
   (((dv.pow 2).const_mul p).div_const 2)).add (((dx.sub_const m).const_mul p).mul dv)).congr_deriv
  unfold p
  ring
 by_contra! h
 have hp:0<p:=mulP hb (subP.mpr hb')
 have hx (t:ℝ):1< o.X t:=by
  obtain⟨u,hu,e⟩:=o.px.exists_mem_Ioc o.posT t 0
  rw[e]
  exact h u ⟨hu.1.le,by simpa using hu.2⟩
 have hm:Monotone f:=monoD df
  (λ t↦mulNN (mulP hp (subP.mpr (hx t))).le (sqNN _))
 obtain⟨s,hs⟩:=o.moves
 have mx:LMax f s:=by
  apply Filter.Eventually.of_forall
  intro u
  obtain⟨z,hz,ez⟩:=pf.exists_mem_Ioc o.posT u (s-o.T)
  rw[ez]
  exact hm (by simpa using hz.2)
 exact(mulP (mulP hp (subP.mpr (hx s))) (sqPos hs)).ne'
  (mx.hasDerivAt_eq_zero (df s))
end Crest
def size (h v a:ℝ):=|h|+|v|+|a|
def admissible (b h v a:ℝ):Prop:=
 (h≤0∨0≤v∨b*v+a≤0)∧(0≤h∨v≤0∨0≤b*v+a)
namespace Crest
lemma scalar {b m:ℝ}(o:Crest b m) (hb:0<b):SC m b b 1 (1-b) o.X o.v o.a:=by
 refine⟨?_,?_,⟨o.T,o.posT,λ t↦⟨o.px t,o.pv t,o.pa t⟩⟩,?_⟩
 ·intro t
  refine⟨o.x t,sub_lt_self _ (o.y t),?_⟩
  unfold v a
  linarith only[mulP hb (o.z t)]
 ·intro t
  refine⟨(o.dx t).congr_deriv (mulC _ _),o.dv t,(o.da t).congr_deriv ?_⟩
  ring
 ·obtain⟨s,h⟩:=o.moves
  exact⟨s,0,.inr (.inl (by unfold v; rw[o.start,sub_self]; exact h))⟩
lemma order {b m:ℝ}(o:Crest b m) (hb:0<b) (hb':b<1) (hm:1<m) (t:ℝ):
  admissible b (o.X t-m) (o.v t) (o.a t)∧0<size (o.X t-m) (o.v t) (o.a t):=by
 have ne:=Cone.excludes hm hb hb' (o.scalar hb) t
 have e:b*o.v t+o.a t=b*(m-Cone.Z b m o.v o.a t):=by
  unfold Cone.Z
  field_simp
  ring
 constructor
 ·unfold admissible
  rw[e]
  constructor
  ·by_contra! h
   exact ne (.inr ⟨(subP.mp h.1).le,h.2.1.le,
    (subP.mp (posMulR h.2.2 hb.le)).le⟩)
  ·by_contra! h
   exact ne (.inl ⟨(subN.mp h.1).le,h.2.1.le,
    (subN.mp (neg_of_mul_neg_right h.2.2 hb.le)).le⟩)
 ·unfold size
  by_contra! h
  have hx:o.X t-m=0:=abs_eq_zero.mp (by linarith only[h,absNN (o.X t-m),absNN (o.v t),absNN (o.a t)])
  have hy:o.v t=0:=abs_eq_zero.mp (by linarith only[h,absNN (o.X t-m),absNN (o.v t),absNN (o.a t)])
  have ha:o.a t=0:=abs_eq_zero.mp (by linarith only[h,absNN (o.X t-m),absNN (o.v t),absNN (o.a t)])
  rw[hy,ha,mulZ,addZ] at e
  have hz:=(mulEq.mp e.symm).resolve_left hb.ne'
  exact ne (.inl ⟨(subEq.mp hx).le,hy.ge,(subEq.mp hz).le⟩)
end Crest
namespace Sep
abbrev Dir:=ℝ×ℝ×ℝ×ℝ
def k (p r:ℝ):=p+r+r^2
def u (p r h v:ℝ):=p*h+k p r*v
def w (p r v a:ℝ):=k p r*(a+(1+r)*v)
def Q (p r h v a:ℝ):=
 k p r*(u p r h v)^2-r*u p r h v*w p r v a+(w p r v a)^2
def G (p r h v a:ℝ):=
 (2*k p r*u p r h v-r*w p r v a)*p*h*v
def directions (b p lo:ℝ):Set Dir:=
 {z | z∈Icc (0,-1,-1,-1) (2,1,1,1)∧
  p*lo≤(1+z.1)*k p z.1∧size z.2.1 z.2.2.1 z.2.2.2=1∧
  admissible b z.2.1 z.2.2.1 z.2.2.2}
private lemma compactDirections (b p lo:ℝ):Cpct (directions b p lo):=by
 have hr:IsClosed {z:Dir | p*lo≤(1+z.1)*k p z.1}:=by
  apply closedLe cConst
  unfold k
  fun_prop
 have hs:IsClosed {z:Dir | size z.2.1 z.2.2.1 z.2.2.2=1}:=by
  apply isClosed_eq _ cConst
  unfold size
  fun_prop
 have ch:Cts (λ z:Dir↦z.2.1):=cSnd.fst
 have cv:Cts (λ z:Dir↦z.2.2.1):=cSnd.snd.fst
 have ca:Cts (λ z:Dir↦b*z.2.2.1+z.2.2.2):=by fun_prop
 have H₁:=(closedLe ch (cConst (y:=0))).union
  ((closedLe (cConst (y:=0)) cv).union (closedLe ca (cConst (y:=0))))
 have H₂:=(closedLe (cConst (y:=0)) ch).union
  ((closedLe cv (cConst (y:=0))).union (closedLe (cConst (y:=0)) ca))
 exact ccIcc.inter_right (hr.inter (hs.inter (H₁.inter H₂)))
private lemma nonzero {b p r h v a:ℝ}
  (hp:0<p) (hb:b<1) (hr:0≤r) (hs:size h v a=1)
  (ha:admissible b h v a):0<Q p r h v a:=by
 have hk:0<k p r:=by unfold k; positivity
 have hc:0<k p r-r^2/4:=by unfold k; linarith only[hp,hr,sqNN r]
 have hh:0<1+r-b:=by linarith only[hr,hb]
 have e:Q p r h v a=(k p r-r^2/4)*(u p r h v)^2+
   (w p r v a-r*u p r h v/2)^2:=by unfold Q; ring
 rw[e]
 by_cases hu:u p r h v=0
 ·rw[hu,mulZ,zeroDiv,subZ,zero_pow (by decide:2≠0),mulZ,zeroAdd]
  apply sqPos
  intro hw
  have hw':=(mulEq.mp hw).resolve_left hk.ne'
  unfold u at hu
  rcases ltTri v 0 with hv|hv|hv
  ·have hv':=mulPN hh hv
   have ht:0<h:=posMulR (by linarith only[hu,mulPN hk hv]) hp.le
   rcases ha.1 with h₁ | h₂ | h₃
   ·exact ht.not_ge h₁
   ·exact hv.not_ge h₂
   ·linarith only[hv',hw',h₃]
  ·rw[hv,mulZ,addZ] at hu hw'
   have hn:=(mulEq.mp hu).resolve_left hp.ne'
   simp[size,hn,hv,hw'] at hs
  ·have hv':=mulP hh hv
   have ht:h<0:=neg_of_mul_neg_right (by linarith only[hu,mulP hk hv]) hp.le
   rcases ha.2 with h₁ | h₂ | h₃
   ·exact ht.not_ge h₁
   ·exact hv.not_ge h₂
   ·linarith only[hv',hw',h₃]
 ·exact addPN (mulP hc (sqPos hu)) (sqNN _)
private lemma normed {b p lo r h v a:ℝ}(hr:r∈Icc (0:ℝ) 2)
  (hl:p*lo≤(1+r)*k p r) (ha:admissible b h v a) (hs:0<size h v a):
  (r,h/size h v a,v/size h v a,a/size h v a)∈directions b p lo:=by
 let t:=size h v a
 have H:|h/t|+|v/t|+|a/t|=1:=by
  simp only[abs_div,abs_of_pos (show 0<t from hs),←add_div]
  exact div_self hs.ne'
 have Hh:=abs_le.mp (show |h/t|≤1 by linarith only[H,absNN (v/t),absNN (a/t)])
 have Hv:=abs_le.mp (show |v/t|≤1 by linarith only[H,absNN (h/t),absNN (a/t)])
 have Ha:=abs_le.mp (show |a/t|≤1 by linarith only[H,absNN (h/t),absNN (v/t)])
 refine⟨⟨⟨hr.1,Hh.1,Hv.1,Ha.1⟩,⟨hr.2,Hh.2,Hv.2,Ha.2⟩⟩,hl,H,?_⟩
 change admissible b (h/t) (v/t) (a/t)
 unfold admissible
 rw[←mulDivA,←add_div]
 exact⟨ha.1.imp (λ H↦divNP H hs.le)
  (Or.imp (λ H↦div_nonneg H hs.le) (λ H↦divNP H hs.le)),
  ha.2.imp (λ H↦div_nonneg H hs.le)
  (Or.imp (λ H↦divNP H hs.le) (λ H↦div_nonneg H hs.le))⟩
structure Bounds (b p lo:ℝ) where
 L:ℝ
 M:ℝ
 pl:0<L
 pm:0<M
 bound:∀r h v a:ℝ,r∈Icc (0:ℝ) 2→p*lo≤(1+r)*k p r→
  admissible b h v a→0<size h v a→
  L*size h v a^2≤r*Q p r h v a∧Q p r h v a≤M*size h v a^2∧
  |G p r h v a|≤M*size h v a^3
lemma bounds {b p lo:ℝ}(hb:b<1) (hp:0<p) (hp':p≤1) (hlo:1<lo) (hl:lo≤11):
  Nonempty (Bounds b p lo):=by
 have hne:(directions b p lo).Nonempty:=by
  refine⟨(2,1,0,0),⟨⟨by norm_num,by norm_num,by norm_num,by norm_num⟩,
   ⟨by norm_num,by norm_num,by norm_num,by norm_num⟩⟩,?_,?_,?_⟩
  ·change p*lo≤(1+2)*k p 2
   unfold k
   linarith only[mulLeL hl hp.le,hp']
  ·norm_num[size]
  ·norm_num[admissible]
 let q:=λ z:Dir↦Q p z.1 z.2.1 z.2.2.1 z.2.2.2
 let g:=λ z:Dir↦G p z.1 z.2.1 z.2.2.1 z.2.2.2
 have cq:Cts q:=by unfold q Q u w k; fun_prop
 have cg:Cts g:=by unfold g G u w k; fun_prop
 have pos (z:Dir) (hz:z∈directions b p lo):0<q z:=
  nonzero hp hb hz.1.1.1 hz.2.2.1 hz.2.2.2
 obtain⟨i,hi,mi⟩:=(compactDirections b p lo).exists_isMinOn hne (cFst.mul cq).continuousOn
 obtain⟨j,hj,mj⟩:=(compactDirections b p lo).exists_isMaxOn hne (cq.add cg.abs).continuousOn
 have ir:0< i.1:=lt_of_le_of_ne hi.1.1.1 (by
  intro e
  have h:=hi.2.1
  rw[←e] at h
  unfold k at h
  linarith only[h,mulLtL hlo hp])
 refine⟨⟨i.1*q i,q j+|g j|,mulP ir (pos i hi),
  addPN (pos j hj) (absNN _),?_⟩⟩
 intro r h v a hr hpr ha hs
 let t:=size h v a
 let z:Dir:=(r,h/t,v/t,a/t)
 have hz:z∈directions b p lo:=normed hr hpr ha hs
 have low:i.1*q i≤r*q z:=minIff.mp mi z hz
 have high:q z+|g z|≤q j+|g j|:=maxIff.mp mj z hz
 have eq:q z*t^2=Q p r h v a:=by
  change Q p r (h/t) (v/t) (a/t)*t^2=_
  have ht:0<t:=hs
  unfold Q u w
  field_simp
 have eg:|g z| *t^3=|G p r h v a|:=by
  have ht:0<t:=hs
  rw[←abs_of_pos (powP ht 3),←abs_mul]
  congr 1
  change G p r (h/t) (v/t) (a/t)*t^3=_
  unfold G u w
  field_simp
 refine⟨?_,?_,?_⟩
 ·rw[←eq,←mulA]
  exact mulLeR low (sqNN t)
 ·rw[←eq]
  exact mulLeR (by linarith only[high,absNN (g z)]) (sqNN t)
 ·rw[←eg]
  exact mulLeR (by linarith only[high,pos z hz]) (powP hs 3).le
end Sep
namespace Sep
private lemma root {p m:ℝ}(hp:0<p) (hp':p≤1) (hm:1<m) (hm':m≤11):
  ∃r∈Icc (0:ℝ) 2,(1+r)*k p r=p*m:=by
 have co:Cts (λ r:ℝ↦(1+r)*k p r):=by unfold k; fun_prop
 apply ivtIcc (by norm_num:(0:ℝ)≤2) co.continuousOn
 constructor<;>dsimp [k]
 ·linarith only[mulLtL hm hp]
 ·linarith only[mulLeL hm' hp.le,hp']
private lemma derivative {b p m:ℝ}(o:Crest b m) (e:p=b*(1-b)) {r:ℝ}
  (he:(1+r)*k p r=p*m) (t:ℝ):
  HD (λ s↦Q p r (o.X s-m) (o.v s) (o.a s))
    (r*Q p r (o.X t-m) (o.v t) (o.a t)+G p r (o.X t-m) (o.v t) (o.a t)) t:=by
 let U:Fn:=λ s↦u p r (o.X s-m) (o.v s)
 let W:Fn:=λ s↦w p r (o.v s) (o.a s)
 have dx:HD o.X (o.X t*o.v t) t:=o.dx t
 have du:HD U (W t+p*(o.X t-m)*o.v t) t:=by
  apply(((dx.sub_const m).const_mul p).add ((o.dv t).const_mul (k p r))).congr_deriv
  unfold W w
  linear_combination-o.v t*he
 have dw:HD W (r*W t-k p r*U t) t:=by
  apply(((o.da t).add ((o.dv t).const_mul (1+r))).const_mul (k p r)).congr_deriv
  rw[←e]
  unfold U W u w k
  ring
 apply((((du.pow 2).const_mul (k p r)).sub ((du.const_mul r).mul dw)).add (dw.pow 2)).congr_deriv
 unfold Q G U W
 ring
def radius {b p lo:ℝ}(d:Bounds b p lo):=Real.sqrt ((d.L/d.M)^3/2)
lemma radius_pos {b p lo:ℝ}(d:Bounds b p lo):0< radius d:=
 Real.sqrt_pos.mpr (half_pos (powP (divP d.pl d.pm) _))
lemma separated {b p lo m:ℝ}(hp:0<p) (hlo:1<lo) (e:p=b*(1-b))
  (d:Bounds b p lo) (hm:lo≤m) (hm':m≤11) (o:Crest b m)
  (order:∀t,admissible b (o.X t-m) (o.v t) (o.a t))
  (neq:∀t,0<size (o.X t-m) (o.v t) (o.a t)) (s:ℝ):
  radius d≤size (o.X s-m) (o.v s) (o.a s):=by
 obtain⟨r,hr,he⟩:=root hp (by nlinarith only[e,sqNN (2*b-1)]) (hlo.trans_le hm) hm'
 let q:Fn:=λ t↦Q p r (o.X t-m) (o.v t) (o.a t)
 let g:Fn:=λ t↦G p r (o.X t-m) (o.v t) (o.a t)
 let n:Fn:=λ t↦size (o.X t-m) (o.v t) (o.a t)
 have cmp (t:ℝ):d.L*n t^2≤r*q t∧q t≤d.M*n t^2∧|g t|≤d.M*n t^3:=
  d.bound _ _ _ _ hr ((mulLeL hm hp.le).trans he.ge) (order t) (neq t)
 have per:Per q o.T:=by intro t; simp only[q,o.px t,o.pv t,o.pa t]
 obtain⟨t,hz,ht⟩:=periodic_max o.posT (w:=λ t↦-q t)
  (λ t↦argEq Neg.neg (per t)) (λ t↦(derivative o e he t).neg)
 change-(r*q t+g t)=0 at hz
 have lower:d.L*n t^2≤d.M*n t^3:=by
  linarith only[(cmp t).1,(cmp t).2.2,neg_le_abs (g t),hz]
 have l:d.L/d.M≤n t:=by
  apply(divLe d.pm).mpr
  apply le_of_mul_le_mul_right _ (powP (neq t) 2)
  linarith only[lower]
 have hq:0<q t:=posMulR
  ((mulP d.pl (powP (neq t) 2)).trans_le (cmp t).1) hr.1
 have u₁:d.L*(d.L/d.M)^2≤2*(d.M*n s^2):=by
  calc
   d.L*(d.L/d.M)^2≤d.L*n t^2:=
    mulLeL (powLeL (divP d.pl d.pm).le l _) d.pl.le
   _≤r*q t:=(cmp t).1
   _≤2*(d.M*n s^2):=mulLe hr.2 ((neg_le_neg_iff.mp (ht s)).trans
    (cmp s).2.1) hq.le (by norm_num)
 apply(sq_le_sq₀ (radius_pos d).le (neq s).le).mp
 unfold radius
 rw[Real.sq_sqrt (half_pos (powP (divP d.pl d.pm) 3)).le]
 apply le_of_mul_le_mul_left _ d.pm
 have eq:d.M*((d.L/d.M)^3/2)=d.L*(d.L/d.M)^2/2:=by
  have hM:=d.pm
  field_simp
 rw[eq]
 linarith only[u₁]
end Sep
def swing (T:ℝ) (f:Fn):Prop:=
 ∃l r:ℝ,l≤r∧r≤l+T∧(∀t∈Icc l r,0≤f t)∧
  ∀t∈Icc r (l+T),f t≤0
private lemma variation {T C:ℝ}{f g:Fn}(pf:Per f T)
  (pg:Per g T) (df:∀t,HD f (g t) t) (cg:Cts g)
  (pos:∀t,0<f t) (bound:∀t,f t≤C) (arcs:swing T g):
  (∫ t in (0:ℝ)..T,|g t|)≤2*C:=by
 obtain⟨l,r,hl,hr,h₁,h₂⟩:=arcs
 have per:Per (λ t↦|g t|) T:=λ t↦argEq abs (pg t)
 have e₁:(∫ t in l..r,|g t|)=f r-f l:=by
  have e:EqOn (λ t↦|g t|) g (uIcc l r):=by
   rw[uIcc_of_le hl]
   exact λ t ht↦abs_of_nonneg (h₁ t ht)
  rw[intCongr e]
  exact intFTC (λ t _↦df t) (cg.intervalIntegrable l r)
 have e₂:(∫ t in r..l+T,|g t|)=-(f l-f r):=by
  have e:EqOn (λ t↦|g t|) (λ t↦-g t) (uIcc r (l+T)):=by
   rw[uIcc_of_le hr]
   exact λ t ht↦abs_of_nonpos (h₂ t ht)
  rw[intCongr e,intNeg,
   intFTC (λ t _↦df t)
    (cg.intervalIntegrable r (l+T)),pf l]
 have shift:=per.intervalIntegral_add_eq 0 l
 rw[zeroAdd] at shift
 rw[shift,←intAdj
  (cg.abs.intervalIntegrable l r) (cg.abs.intervalIntegrable r (l+T)),e₁,e₂]
 linarith only[pos l,bound r]
private lemma filter_variation {T a:ℝ}{f g:Fn}(ht:0<T) (ha:0<a)
  (cf:Cts f) (cg:Cts g) (pg:Per g T)
  (dg:∀t,HD g (f t-a*g t) t):
  a*(∫ t in (0:ℝ)..T,|g t|)≤(∫ t in (0:ℝ)..T,|f t|):=by
 apply le_of_forall_pos_le_add
 intro ε hε
 let e:=ε/(a*T)
 have he:0<e:=divP hε (mulP ha ht)
 let U:=λ t↦Real.sqrt (g t^2+e^2)
 let V:=λ t↦g t*(f t-a*g t)/U t
 have pos (t:ℝ):0<g t^2+e^2:=by positivity
 have up (t:ℝ):0<U t:=Real.sqrt_pos.mpr (pos t)
 have sq (t:ℝ):U t^2=g t^2+e^2:=Real.sq_sqrt (pos t).le
 have pu:Per U T:=by intro t; simp only[U,pg t]
 have du (t:ℝ):HD U (V t) t:=by
  apply((((dg t).pow 2).add_const (e^2)).sqrt (pos t).ne').congr_deriv
  change _/(2*U t)=_
  unfold V
  have un:=(up t).ne'
  field_simp
  ring
 have cu:Cts U:=contIff.mpr λ t↦(du t).continuousAt
 have cv:Cts V:=by unfold V; exact(cg.mul (cf.sub (cg.const_mul a))).div cu (λ t↦(up t).ne')
 have zero:(∫ t in (0:ℝ)..T,V t)=0:=by
  rw[intFTC (λ t _↦du t) (cv.intervalIntegrable _ _),
   show U T=U 0 by simpa using pu 0,sub_self]
 have le (t:ℝ):a*|g t|+V t≤|f t|+a*e:=by
  have hg:|g t|≤U t:=by
   apply(sq_le_sq₀ (absNN _) (up t).le).mp
   rw[sq_abs,sq]
   exact leAddR (sqNN _)
  have ee:e≤U t:=by
   apply(sq_le_sq₀ he.le (up t).le).mp
   rw[sq]
   exact le_add_of_nonneg_left (sqNN _)
  have hn:g t*f t≤U t*|f t|:=
   (le_abs_self _).trans ((abs_mul _ _).le.trans (mulLeR hg (absNN _)))
  apply le_of_mul_le_mul_right _ (up t)
  rw[add_mul,show V t*U t=g t*(f t-a*g t) from divMul _ (up t).ne']
  have H:|g t| *U t≤(g t)^2+e*U t:=by
   linarith only[sq t,mulLeR hg (up t).le,mulLeL ee he.le]
  linarith only[hn,mulLeL H ha.le]
 have lhs:Cts (λ t↦a*|g t|+V t):=(cg.abs.const_mul a).add cv
 have rhs:Cts (λ t↦|f t|+a*e):=cf.abs.add cConst
 have I:=intMono (μ:=volume) ht.le
  (lhs.intervalIntegrable _ _) (rhs.intervalIntegrable _ _) (λ t _↦le t)
 rw[intSum ((cg.abs.const_mul a).intervalIntegrable _ _) (cv.intervalIntegrable _ _),
  intCMul,zero,addZ,
  intSum (cf.abs.intervalIntegrable _ _) intConst,
  intC,subZ,smEq] at I
 have H:T*(a*e)=ε:=by unfold e; field_simp
 rwa[H] at I
def Crest.Least {b m:ℝ}(o:Crest b m):Prop:=
 ∀s:ℝ,0<s→(∀t,o.X (t+s)=o.X t∧o.v (t+s)=o.v t∧
  o.a (t+s)=o.a t)→ o.T≤s
lemma Crest.one_swing {b m:ℝ}(o:Crest b m) (hb:0<b) (hb':b<1)
  (hm:1<m) (least:o.Least):swing o.T (λ t↦o.X t*o.v t):=by
 obtain⟨l,hl,hr,vl,vr,rise,fall⟩:=Cone.two_at hm hb hb' (o.scalar hb) o.posT
  (λ t↦⟨o.px t,o.pv t,o.pa t⟩) least o.peak
 refine⟨l,0,hl.le,hr.le,?_,?_⟩
 ·intro t ht
  apply mulNN (o.x t).le
  rcases ht.1.eq_or_lt with e|h
  ·exact(e▸vl:o.v t=0).ge
  rcases ht.2.eq_or_lt with e|h'
  ·rw[e,vr]
  exact(rise t ⟨h,h'⟩).le
 ·intro t ht
  apply mulNP' (o.x t).le
  rcases ht.1.eq_or_lt with e|h
  ·rw[←e,vr]
  rcases ht.2.eq_or_lt with e|h'
  ·rw[e,o.pv,vl]
  exact(fall t ⟨h,h'⟩).le
private lemma velocity {b m x y z:ℝ}(hb:0<b) (hb':b<1) (hm:1<m):
  size (x-m) (m-y) (b*(y-z))≤6*(|x*(m-y)|+|z-y|+|x-z|)+2*(m-y):=by
 have h:|x-m|≤|x-z|+|z-y|+|m-y|:=by
  rw[abs_le]
  constructor<;>linarith only[neg_le_abs (x-z),neg_le_abs (z-y),le_abs_self (m-y),
   le_abs_self (x-z),le_abs_self (z-y),neg_le_abs (m-y)]
 have ha:|b*(y-z)|≤|z-y|:=by
  rw[abs_mul,abs_of_pos hb,abs_sub_comm y z]
  exact mulLeOneL (absNN _) hb'.le
 have hv:|m-y|≤2*(|x*(m-y)|+|z-y|+|x-z|)+(m-y):=by
  by_cases h₁:0≤m-y
  ·rw[abs_of_nonneg h₁]
   exact le_add_of_nonneg_left (by positivity)
  rw[abs_of_neg (not_le.mp h₁)]
  by_cases h₂:1≤x
  ·have e:=mul_le_mul_of_nonpos_right h₂ (not_le.mp h₁).le
   linarith only[e,neg_le_abs (x*(m-y)),absNN (z-y),absNN (x-z)]
  ·linarith only[hm,not_le.mp h₂,neg_le_abs (x-z),neg_le_abs (z-y),absNN (x*(m-y))]
 unfold size
 linarith only[h,ha,hv,absNN (x*(m-y)),absNN (x-z)]
private lemma duration {b m lo:ℝ}(hb:0<b) (hb':b<1)
  (hlo:1<lo) (hl:lo≤m) (hm:m≤11)
  (d:Sep.Bounds b (b*(1-b)) lo) (o:Crest b m) (G:o.Least):
  o.T≤12*(cap b+cap b/b+cap b/(1-b))/Sep.radius d:=by
 have hc:=subP.mpr hb'
 have cX:Cts o.X:=contIff.mpr λ t↦(o.dx t).continuousAt
 have cY:Cts o.Y:=contIff.mpr λ t↦(o.dy t).continuousAt
 have cZ:Cts o.Z:=contIff.mpr λ t↦(o.dz t).continuousAt
 have cv:Cts o.v:=contIff.mpr λ t↦(o.dv t).continuousAt
 have cap₀:=(o.upper hb hb' hm).2
 let f:Fn:=λ t↦o.X t*o.v t
 let g:Fn:=λ t↦o.Z t-o.Y t
 let h:Fn:=λ t↦o.X t-o.Z t
 have cf:Cts f:=cX.mul cv
 have cg:Cts g:=cZ.sub cY
 have ch:Cts h:=cX.sub cZ
 have pf:Per f o.T:=by intro t; simp only[f,o.px t,o.pv t]
 have pg:Per g o.T:=by intro t; simp only[g,o.pz t,o.py t]
 have ph:Per h o.T:=by intro t; simp only[h,o.px t,o.pz t]
 have H₁:=variation o.px pf o.dx cf o.x (λ t↦(cap₀ t).1) (o.one_swing hb hb' (hlo.trans_le hl) G)
 have Hz:=filter_variation o.posT hc cf ch ph (λ t↦(o.dx t).sub (o.dz t))
 have Hy:=filter_variation o.posT hb (ch.const_mul (1-b)) cg pg
  (λ t↦(o.dz t).sub (o.dy t))
 simp only[abs_mul,abs_of_pos hc,intCMul] at Hy
 have H₂:(∫ t in (0:ℝ)..o.T,|g t|)≤2*(cap b/b):=by
  rw[←mulDivA]
  apply(leDiv hb).mpr
  rw[mulC]
  exact(Hy.trans Hz).trans H₁
 have H₃:(∫ t in (0:ℝ)..o.T,|h t|)≤2*(cap b/(1-b)):=by
  rw[←mulDivA]
  apply(leDiv hc).mpr
  rw[mulC]
  exact Hz.trans H₁
 have H₄:(∫ t in (0:ℝ)..o.T,o.v t)=0:=by
  have hlog (t:ℝ):HD (λ x↦Real.log (o.X x)) (o.v t) t:=by
   apply((o.dx t).log (o.x t).ne').congr_deriv
   exact mulDivL _ (o.x t).ne'
  rw[intFTC (λ t _↦hlog t)
   (cv.intervalIntegrable _ _),show o.X o.T=o.X 0 by simpa using o.px 0,sub_self]
 have low (t:ℝ):Sep.radius d≤6*(|f t|+|g t|+|h t|)+2*o.v t:=
  (Sep.separated (mulP hb hc) hlo rfl d hl hm o
   (λ t↦(o.order hb hb' (hlo.trans_le hl) t).1)
   (λ t↦(o.order hb hb' (hlo.trans_le hl) t).2) t).trans
   (velocity hb hb' (hlo.trans_le hl))
 have cfg:Cts (λ t↦|f t|+|g t|):=cf.abs.add cg.abs
 have cL:Cts (λ t↦|f t|+|g t|+|h t|):=(cf.abs.add cg.abs).add ch.abs
 have hi:=intMono (μ:=volume) o.posT.le intConst
  (((cL.const_mul 6).add (cv.const_mul 2)).intervalIntegrable _ _) (λ t _↦low t)
 simp only[Pi.add_apply] at hi
 rw[intC,subZ,smEq,
  intSum ((cL.const_mul 6).intervalIntegrable _ _)
   ((cv.const_mul 2).intervalIntegrable _ _),
  intCMul,intCMul,H₄,
  intSum (cfg.intervalIntegrable _ _)
   (ch.abs.intervalIntegrable _ _),
  intSum (cf.abs.intervalIntegrable _ _) (cg.abs.intervalIntegrable _ _)] at hi
 apply(leDiv (Sep.radius_pos d)).mpr
 change(∫ t in (0:ℝ)..o.T,|f t|)≤_ at H₁
 linarith only[H₁,H₂,H₃,hi]
lemma uniPer (b lo:ℝ):
  ∃P:ℝ,∀m:ℝ,0<b→b<1→1<lo→lo≤m→m≤11→
   ∀o:Crest b m,o.Least→ o.T≤P:=by
 by_cases h:0<b∧b<1∧1<lo∧lo≤11
 ·obtain⟨d⟩:=Sep.bounds h.2.1 (mulP h.1 (subP.mpr h.2.1))
   (by nlinarith only[sqNN (2*b-1)]) h.2.2.1 h.2.2.2
  exact⟨_,λ _ hb hb' hlo hl hm↦duration hb hb' hlo hl hm d⟩
 ·refine⟨0,λ _ hb hb' hlo hl hm↦?_⟩
  exact False.elim (h ⟨hb,hb',hlo,hl.trans hm⟩)
def timeCap (b lo:ℝ):=(uniPer b lo).choose
abbrev Point:=ℝ×ℝ×ℝ×ℝ×ℝ
def point {b m:ℝ}(o:Crest b m) (s:ℝ):Point:=(m,o.X 0,o.Z 0,o.T,s)
def box (b lo P:ℝ):Set Point:=
 Icc (lo,lo,lo,0,0) (11,cap b,cap b,P,P)
open Bsn Topology
def initSt (b m x z:ℝ):St:=(x,0,b*(m-z))
def initialPoint (b:ℝ) (u:Point):St:=initSt b u.1 u.2.1 u.2.2.1
def fund {b m:ℝ}(c:Cy m b) (T:ℝ):Prop:=
 0<T∧(∀t,c.x (t+T)=c.x t∧c.v (t+T)=c.v t∧c.a (t+T)=c.a t)∧
 ∀s:ℝ,0<s→(∀t,c.x (t+s)=c.x t∧c.v (t+s)=c.v t∧c.a (t+s)=c.a t)→T≤s
private lemma positive_return {b m:ℝ}{T:ℝ}{x v a:Fn}(hb:0<b) (hb':b<1)
  (h₀:0<x 0) (ht:0<T)
  (per:∀t,x (t+T)=x t∧v (t+T)=v t∧a (t+T)=a t)
  (der:∀t,HD x (v t*x t) t∧HD v (a t) t∧
   HD a (b*(1-b)*(m-v t)-(b+(1-b))*a t-b*1*(1-b)*x t) t):
  ∀t,0<x t∧v t<m∧a t<b*(m-v t):=by
 have cv:Cts v:=contIff.mpr λ t↦(der t).2.1.continuousAt
 let J:=λ t↦∫ u in (0:ℝ)..t,v u
 have dj (t:ℝ):HD J (v t) t:=
  intDer (cv.intervalIntegrable 0 t)
   cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
 have dc (t:ℝ):HD (λ u↦x u*Real.exp (-J u)) 0 t:=by
  apply((der t).1.mul (dj t).neg.exp).congr_deriv
  ring
 have pos (t:ℝ):0<x t:=by
  have e:=intFTC (λ u _↦dc u)
   (intConst (a:=(0:ℝ)) (b:=t) (c:=(0:ℝ)))
  simp only[intZ] at e
  exact pos_of_mul_pos_left ((subEq.mp e.symm).trans_gt
   (mulP h₀ (expP _))) (expP _).le
 let y (t:ℝ):=m-v t
 let z (t:ℝ):=m-v t-a t/b
 have py:Per y T:=λ t↦by simp only[y,(per t).2.1]
 have pz:Per z T:=λ t↦by simp only[z,(per t).2.1,(per t).2.2]
 have dz (t:ℝ):HD z ((1-b)*(x t-z t)) t:=by
  apply(((der t).2.1.const_sub m).sub ((der t).2.2.div_const b)).congr_deriv
  unfold z
  field_simp
  ring
 have dy (t:ℝ):HD y (b*(z t-y t)) t:=by
  apply((der t).2.1.const_sub m).congr_deriv
  unfold z y
  field_simp
  ring
 have hz:=barrier ht (subP.mpr hb') pz dz pos
 have hy:=barrier ht hb py dy hz
 intro t
 exact⟨pos t,subP.mp (hy t),by
  rw[mulC]
  exact(divLt hb).mp (subP.mp (hz t))⟩
lemma extend_different {b m:ℝ}{f:ℝ→St}{T s:ℝ}
  (hb:0<b) (hb':b<1) (hf:Fwd m b f) (pos:0<(f 0).1)
  (hT:0<T) (hs:0<s) (he:f T=f 0) (ne:f s≠f 0):
  ∃c:Cy m b,c.state 0=f 0∧
   ∀t,c.x (t+T)=c.x t∧c.v (t+T)=c.v t∧c.a (t+T)=c.a t:=by
 have per:∀t,0≤t→f (t+T)=f t:=
  (hf.shift hT.le).eq_on hf (by simpa using he)
 have jump (t:ℝ) (ht:0≤t) (k:ℕ):f (t+k*T)=f t:=by
  induction k with
  | zero=>simp
  | succ k ih=>
   rw[Nat.cast_succ,add_mul,oneM,←add_assoc,per _ (by positivity),ih]
 have hshift (t:ℝ):∃n:ℕ,0<t+n*T:=by
  obtain⟨n,hn⟩:=exists_nat_gt (-t/T)
  exact⟨n,by linarith only[(divLt hT).mp hn]⟩
 choose n hn using hshift
 let w (t:ℝ):=f (t+n t*T)
 have hw (t:ℝ) (k:ℕ) (ht:0<t+k*T):w t=f (t+k*T):=by
  unfold w
  rw[←jump _ (hn t).le k,←jump _ ht.le (n t)]
  congr 1
  ring
 have hw' (t:ℝ) (ht:0≤t):w t=f t:=jump t ht (n t)
 have pw:Per w T:=by
  intro t
  rw[hw (t+T) (n t) (by linarith only[hn t,hT]),addRC,
   per _ (hn t).le]
 have df (t:ℝ):HD w (field m b (w t)) t:=by
  apply((hf _ (hn t).le).comp_add_const t (n t*T)).congr_of_eventuallyEq
  have hc:CtAt (λ u:ℝ↦u+n t*T) t:=by fun_prop
  filter_upwards[hc.eventually (ltNhd (hn t))] with u hu
  exact hw u (n t) hu
 let x:=λ t↦(w t).1
 let v:=λ t↦(w t).2.1
 let a:=λ t↦(w t).2.2
 have hp:∀t,x (t+T)=x t∧v (t+T)=v t∧a (t+T)=a t:=by
  intro t
  simp only[x,v,a,pw t,and_self]
 have eqs:SC m b b 1 (1-b) x v a:=by
  have pos₀:0<x 0:=by unfold x; rw[hw' _ leR]; exact pos
  have der:∀t,HD x (v t*x t) t∧HD v (a t) t∧
    HD a (b*(1-b)*(m-v t)-(b+(1-b))*a t-b*1*(1-b)*x t) t:=by
   intro t
   have d:=(df t).hasFDerivAt
   have dx:HD x (v t*x t) t:=by
    apply d.fst.hasDerivAt.congr_deriv
    simp[field,x,v]
   have dv:HD v (a t) t:=by
    apply d.snd.fst.hasDerivAt.congr_deriv
    simp[field,a]
   have da:HD a (b*(1-b)*(m-v t-x t)-a t) t:=by
    apply d.snd.snd.hasDerivAt.congr_deriv
    simp[field,x,v,a]
   exact⟨dx,dv,da.congr_deriv (by ring)⟩
  refine⟨positive_return hb hb' pos₀ hT hp der,der,⟨T,hT,hp⟩,s,0,?_⟩
  by_contra! heq
  apply ne
  rw[←hw' _ hs.le,←hw' _ leR]
  exact Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2)
 exact⟨⟨x,v,a,eqs⟩,hw' _ leR,hp⟩
lemma extend_return {b m:ℝ}{f:ℝ→St}{T s:ℝ}
  (hb:0<b) (hb':b<1) (hf:Fwd m b f) (pos:0<(f 0).1)
  (hT:0<T) (hs:0<s) (he:f T=f 0) (ne:(f s).1<(f 0).1):
  ∃c:Cy m b,c.state 0=f 0∧
   ∀t,c.x (t+T)=c.x t∧c.v (t+T)=c.v t∧c.a (t+T)=c.a t:=
 extend_different hb hb' hf pos hT hs he (λ e↦ne.ne (argEq Prod.fst e))
lemma to_crest {b m:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:Cy m b) {T:ℝ}(hT:fund c T):
  ∃(o:Crest b m) (h:ℝ),o.Least∧o.T=T∧
   (∀t,o.X t=c.x (t+h))∧initSt b m (o.X 0) (o.Z 0)=c.state h:=by
 obtain⟨ht,per,least⟩:=hT
 obtain⟨h,hd,top⟩:=periodic_max ht (w:=c.x) (d:=λ t↦c.v t*c.x t)
  (λ t↦(per t).1) (λ t↦(c.eqs.2.1 t).1)
 have hv:=(mulEq.mp hd).resolve_right (c.eqs.1 h).1.ne'
 obtain⟨s,hs⟩:=c.above hb hb'
 have ha:=((Cone.crest hm hb hb' c.eqs hv).resolve_left
  (λ h'↦(hs.trans_le (top s)).not_ge h'.1.le)).2
 let X (t:ℝ):=c.x (t+h)
 let Y (t:ℝ):=m-c.v (t+h)
 let Z (t:ℝ):=m-c.v (t+h)-c.a (t+h)/b
 have hv' (t:ℝ):m-Y t=c.v (t+h):=sub_sub_cancel _ _
 have ha' (t:ℝ):b*(Y t-Z t)=c.a (t+h):=by
  unfold Z Y
  rw[sub_sub_cancel,mulDiv _ hb.ne']
 have hy:Y 0=m:=by simp[Y,hv]
 have hz:b*(m-Z 0)=c.a h:=by simpa only[hy,zeroAdd] using ha' 0
 have hz':m≤Z 0:=leNot λ h'↦
  (hz.trans_lt ha).not_ge (mulNN hb.le (subNN.mpr h'.le))
 have moves:∃t,m-Y t≠0:=by
  by_contra! zero
  have e:c.v=λ _↦0:=by
   funext t
   simpa only[hv',subAdd] using zero (t-h)
  have d:=(c.eqs.2.1 h).2.1
  rw[e] at d
  exact ha.ne (d.unique (dConst _ _))
 let o:Crest b m:={
  X:=X,Y:=Y,Z:=Z,T:=T,posT:=ht
  px:=λ t↦by unfold X; rw[addRC,(per _).1]
  py:=λ t↦by unfold Y; rw[addRC,(per _).2.1]
  pz:=λ t↦by unfold Z; rw[addRC,(per _).2.1,(per _).2.2]
  x:=λ t↦(c.eqs.1 _).1
  y:=λ t↦subP.mpr (c.eqs.1 _).2.1
  z:=λ t↦subP.mpr ((divLt hb).mpr (by
   rw[mulC]; exact(c.eqs.1 _).2.2))
  dx:=λ t↦by
   rw[hv',mulC]
   exact((c.eqs.2.1 _).1).comp_add_const t h
  dy:=λ t↦by
   apply(((c.eqs.2.1 (t+h)).2.1.comp_add_const t h).const_sub m).congr_deriv
   linarith only[ha' t]
  dz:=λ t↦by
   obtain⟨_,dv,da⟩:=c.eqs.2.1 (t+h)
   apply(((dv.comp_add_const t h).const_sub m).sub
    ((da.comp_add_const t h).div_const b)).congr_deriv
   unfold X Z
   field_simp
   ring
  peak:=λ t↦by simp only[X,zeroAdd]; exact top _
  start:=hy,down:=hz',moves:=moves}
 refine⟨o,h,?_,rfl,λ _↦rfl,?_⟩
 ·intro S hS p
  apply least S hS
  intro t
  have h₁ (u:ℝ):o.v u=c.v (u+h):=hv' u
  have h₂ (u:ℝ):o.a u=c.a (u+h):=ha' u
  have h₃ (u:ℝ):o.X u=c.x (u+h):=rfl
  simpa only[h₁,h₂,h₃,show t-h+S+h=t+S by ring,subAdd] using p (t-h)
 ·change initSt b m (X 0) (Z 0)=_
  simp only[initSt,Cy.state,X,zeroAdd,hv,hz]
namespace Aug
open Metric
def Runs {E:Type}[NACG E] [NSp ℝ E] (D:E→E) (f:ℝ→E):Prop:=
 ∀t:ℝ,0≤t→HD f (D (f t)) t
private lemma Runs.cont {E:Type}[NACG E] [NSp ℝ E]
  {D:E→E}{f:ℝ→E}(hf:Runs D f) {T:ℝ}:
  CtOn f (Icc 0 T):=
 λ t ht↦(hf t ht.1).continuousAt.continuousWithinAt
private lemma uniform {E:Type}[NACG E] [NSp ℝ E] [PrSp E]
  {D:E→E}(hd:LLip D) {f:ℝ→E}(hf:Runs D f)
  {T ε:ℝ}(_hT:0≤T) (hε:0<ε):
  ∃δ:ℝ,0<δ∧∀g:ℝ→E,Runs D g→
   dist (g 0) (f 0)<δ→∀t∈Icc 0 T,dist (g t) (f t)<ε:=by
 obtain⟨M,hM⟩:=ccIcc.exists_bound_of_continuousOn (hf.cont (T:=T))
 let S:Set E:=closedBall 0 (M+ε)
 have hS:Cpct S:=isCompact_closedBall _ _
 obtain⟨K,hK⟩:=LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  hd.locallyLipschitzOn
 refine⟨ε/Real.exp (K*T),divP hε (expP _),?_⟩
 intro g hg hδ t ht
 by_contra! hbad
 let B:=Icc 0 T ∩ (λ t↦dist (g t) (f t)) ⁻¹' Ici ε
 have hB:Cpct B:=
  (ccIcc (a:=(0:ℝ)) (b:=T)).of_isClosed_subset
   ((continuous_dist.comp_continuousOn (hg.cont.prodMk hf.cont)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
   inter_subset_left
 obtain⟨s,⟨hs,hs'⟩,hmin⟩:=hB.exists_isMinOn
  ⟨t,ht,hbad⟩ cOnId
 change ε≤dist (g s) (f s) at hs'
 have hfin (t:ℝ) (ht:t∈Ico 0 s):f t∈S:=by
  apply inCB.mpr
  rw[distZ]
  exact(hM t ⟨ht.1,ht.2.le.trans hs.2⟩).trans (leAddR hε.le)
 have hgin (t:ℝ) (ht:t∈Ico 0 s):g t∈S:=by
  have hsmall:dist (g t) (f t)<ε:=by
   by_contra! hn
   exact ht.2.not_ge (minIff.mp hmin t ⟨⟨ht.1,ht.2.le.trans hs.2⟩,hn⟩)
  apply inCB.mpr
  apply(dist_triangle _ (f t) _).trans
  rw[distZ,add_comm M]
  exact addLe hsmall.le (hM t ⟨ht.1,ht.2.le.trans hs.2⟩)
 have hbound:=dist_le_of_trajectories_ODE_of_mem
  (v:=λ _↦D) (s:=λ _↦S) (λ _ _↦hK)
  hg.cont (λ u hu↦(hg u hu.1).hasDerivWithinAt) hgin
  hf.cont (λ u hu↦(hf u hu.1).hasDerivWithinAt) hfin
  leR s ⟨hs.1,leR⟩
 rw[subZ] at hbound
 have cmp:Real.exp (K*s)≤Real.exp (K*T):=
  expLe.mpr (mulLeL hs.2 K.coe_nonneg)
 exact((ltDiv (expP _)).mp hδ).not_ge
  (hs'.trans (hbound.trans (mulLeL cmp dist_nonneg)))
lemma Runs.eq_on {E:Type}[NACG E] [NSp ℝ E] [PrSp E]
  {D:E→E}(hd:LLip D) {f g:ℝ→E}(hf:Runs D f) (hg:Runs D g)
  (he:f 0=g 0):∀t,0≤t→f t=g t:=by
 intro t ht
 by_contra ne
 obtain⟨δ,hδ,h⟩:=uniform hd hg ht (dist_pos.mpr ne)
 exact(lt_irrefl _) (h f hf (by simpa only[he,dist_self] using hδ) t ⟨ht,leR⟩)
lemma joint {E:Type}[NACG E] [NSp ℝ E] [PrSp E]
  {D:E→E}(hd:LLip D) {A:Type}[TopologicalSpace A] {r:Set A}{T:ℝ}
  {f:A→ℝ→E}{τ:A→ℝ}(hf:∀x∈r,Runs D (f x))
  (h₀:CtOn (λ x↦f x 0) r)
  (ht:Cts τ) (hT:∀x∈r,τ x∈Icc 0 T):
  CtOn (λ x↦f x (τ x)) r:=by
 intro x hx
 have hc:CtAt (λ y↦f x (τ y)) x:=
  ((hf x hx _ (hT x hx).1).continuousAt).comp ht.continuousAt
 apply Metric.tendsto_nhds.mpr
 intro ε he
 obtain⟨δ,hδ,h⟩:=uniform hd (hf x hx) ((hT x hx).1.trans (hT x hx).2) (half_pos he)
 filter_upwards[selfNhd,Metric.tendsto_nhds.mp (h₀ x hx) δ hδ,
  Metric.tendsto_nhds.mp hc.continuousWithinAt (ε/2) (half_pos he)] with y hy ha hb
 have e:dist (f y (τ y)) (f x (τ y))<ε/2:=
  h _ (hf y hy) ha _ (hT y hy)
 exact lt_of_le_of_lt (dist_triangle _ (f x (τ y)) _) ((add_lt_add e hb).trans_eq (add_halves ε))
end Aug
namespace Model
end Model
end Sh
end
section
private lemma posFilt {w f:Fn}{T b:ℝ}(ht:0<T) (hb:0<b)
  (per:Per w T) (pos:∀t,0<f t)
  (der:∀t,HD w (f t-b*w t) t):∀t,0<w t:=by
 have cont:Cts w:=contIff.mpr λ t↦(der t).continuousAt
 obtain⟨s,_,hs⟩:=ccIcc.exists_isMinOn
  (Set.nonempty_Icc.mpr (leAddR ht.le:(0:ℝ)≤0+T)) cont.continuousOn
 have mini:∀t,w s≤w t:=by
  intro t
  have him:w t∈w '' Set.Icc 0 (0+T):=by
   rw[per.image_Icc ht]
   exact inRng t
  obtain⟨u,hu,he⟩:=him
  exact he▸(minIff.mp hs u hu)
 have localmin:LMin w s:=(isMinOn_univ_iff.mpr mini).isLocalMin Filter.univ_mem
 have hz:=localmin.deriv_eq_zero
 rw[(der s).deriv] at hz
 have hw:0<w s:=by
  by_contra! hn
  linarith[pos s,mulNP' hb.le hn]
 exact λ t↦hw.trans_le (mini t)
private lemma swap_filters {m r:ℝ}{x v a:Fn}(hr:0< r) (hr':r<1)
  (hc:SC m r r 1 (1-r) x v a):
  SC m (1-r) (1-r) 1 (1-(1-r)) x v a:=by
 obtain⟨pos,der,⟨T,ht,per⟩,ne⟩:=hc
 let w:Fn:=λ t↦(1-r)*(m-v t)-a t
 have pw:Per w T:=by
  intro t
  simp only[w,(per t).2.1,(per t).2.2]
 have hpos:∀t,0<w t:=by
  apply posFilt (f:=λ t↦r*(1-r)*x t) ht hr pw
  ·exact λ t↦mulP (mulP hr (subP.mpr hr')) (pos t).1
  intro t
  obtain⟨_,hv,ha⟩:=der t
  have hw:=(((hv.const_sub m).const_mul (1-r)).sub ha)
  have eq:r*(1-r)*x t-r*w t=(1-r)*-(a t)-
    (r*(1-r)*(m-v t)-(r+(1-r))*a t-r*1*(1-r)*x t):=by unfold w; ring
  rw[eq]
  exact hw
 refine⟨λ t↦⟨(pos t).1,(pos t).2.1,subP.mp (hpos t)⟩,?_,⟨T,ht,per⟩,ne⟩
 intro t
 obtain⟨hx,hv,ha⟩:=der t
 refine⟨hx,hv,?_⟩
 convert ha using 1
 ring
lemma reduced_swap {m r:ℝ}(hr:0< r) (hr':r<1):
  Reduced m r↔Reduced m (1-r):=by
 have eq:SC m r r 1 (1-r)=SC m (1-r) (1-r) 1 (1-(1-r)):=by
  funext x v a
  apply propext
  refine⟨swap_filters hr hr',λ hc↦?_⟩
  simpa only[sub_sub_cancel] using swap_filters (subP.mpr hr') (sub_lt_self 1 hr) hc
 exact iff_of_eq (argEq OneOrbit eq)
lemma project_iff_ordered:
  (type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement)↔
  (∀m r:ℝ,1<m→0< r→ r≤1/2→Reduced m r):=by
 rw[project_iff_reduced]
 constructor
 ·exact λ h m r hm hr hr'↦h m r hm hr (by linarith)
 intro h m r hm hr hr'
 by_cases hle:r≤1/2
 ·exact h m r hm hr hle
 exact(reduced_swap hr hr').mpr (h m (1-r) hm (subP.mpr hr') (by linarith))
end
section
namespace Rise
open Widen Bridge Set Filter Function Topology MeasureTheory
private def L (o:Orb) (b t:ℝ):=b+o.q t
private def M (o:Orb) (b t:ℝ):=1+o.q t-b
private def H (o:Orb) (b m t:ℝ):=b*(m-o.v t)-o.a t-o.U t
private lemma posL {o:Orb}{b:ℝ}(hb':b≤1/2) (hp:o.p=b*(1-b)) (t:ℝ):
  0<L o b t:=by
 unfold L
 linarith only[slope_lower o (b:=b) (by linarith) hp t]
private lemma posM {o:Orb}{b:ℝ}(hb':b≤1/2) (hp:o.p=b*(1-b)) (t:ℝ):
  0<M o b t:=by
 have h:=posL hb' hp t
 unfold L at h
 unfold M
 linarith
private lemma up {o:Orb}{b:ℝ}(hp:o.p=b*(1-b)) (t:ℝ):
  o.U t=o.dq t+L o b t*M o b t:=by
 unfold Orb.dq L M
 rw[hp]
 ring
private lemma eqv {o:Orb}{m b:ℝ}(hp:o.p=b*(1-b)) (motion:Motion o m) (t:ℝ):
  ((1+o.q t)*L o b t+o.dq t)*o.v t=
  b*m*L o b t+o.x t-(1+o.q t)*o.U t-(1+o.q t)*H o b m t:=by
 unfold H L Orb.dq
 have h:=motion t
 rw[hp] at h⊢
 linear_combination-h
private lemma vstart {o:Orb}{mid:ℝ}(arcs:Arcs o mid) {t:ℝ}(ht:0<t)
  (rise:∀r∈Ioc 0 t,0< o.dq r):0< o.v 0:=by
 apply posMulR (o.critical arcs.start)
 by_contra! hn
 obtain⟨r,hr,hs⟩:=(((o.hdq 0).tendsto_slope_zero_right.eventually
  (gtNhd hn)).and (evMem.mpr (Ioo_mem_nhdsGT ht))).exists
 simp only[smEq,zeroAdd,arcs.start,subZ] at hr
 exact(mulP (inv_pos.mpr hs.1) (rise r ⟨hs.1,hs.2.le⟩)).not_ge hr.le
private lemma ascending {o:Orb}{mid:ℝ}(arcs:Arcs o mid) {t:ℝ}(ht:t∈Ioc 0 o.T)
  (hw:0< o.dq t):∀r∈Ioc 0 t,0< o.dq r:=by
 have ht':t< o.T:=ht.2.lt_of_ne λ e↦by
  have per:Per o.dq o.T:=by
   intro u
   simp only[Orb.dq,o.perU u,o.perq u]
  rw[e,←zeroAdd o.T,per,arcs.start] at hw
  exact(lt_irrefl _ hw)
 have cq:Cts o.q:=contIff.mpr λ u↦(o.hq u).continuousAt
 have cw:Cts o.dq:=contIff.mpr λ u↦(o.hdq u).continuousAt
 have step (r:ℝ) (hr:r∈Ioc 0 t) (hn:o.dq r≤0):r≤mid∧mid<t:=by
  obtain⟨u,hu,hz⟩:=intermediate_value_Ico hr.2 cw.continuousOn
   (show(0:ℝ)∈Ico (o.dq r) (o.dq t) from⟨hn,hw⟩)
  have hu':u=mid:=by
   by_contra ne
   exact(arcs.regular u ⟨hr.1.trans_le hu.1,hu.2.trans ht'⟩ ne).1 hz
  exact hu'▸hu
 intro r hr
 by_contra! hn
 obtain⟨hl,hu⟩:=step r hr hn
 have hmono:SMOn o.q (Icc mid t):=by
  apply strictOnD (cvxIcc _ _) cq.continuousOn
  intro y hy
  rw[intIcc] at hy
  rw[show deriv o.q y=o.dq y from(o.hq y).deriv]
  by_contra! bad
  exact hy.1.not_ge (step y ⟨(hr.1.trans_le hl).trans hy.1,hy.2.le⟩ bad).1
 exact(arcs.levels t).2.not_gt (hmono ⟨leR,hu.le⟩ ⟨hu.le,leR⟩ hu)
private lemma avoid {f:ℝ→ℝ}{t:ℝ}(ht:0<t) (h0:f 0<0)
  (cf:Cts f)
  (hn:∀r∈Ioc 0 t,0≤f r→∃d,HD f d r∧d<0):
  f t<0:=by
 by_contra! bad
 have hc:=(ccIcc (a:=(0:ℝ)) (b:=t)).inter_right
  (closedLe (cConst (y:=(0:ℝ))) cf)
 obtain⟨u,⟨hu,hu'⟩,hmin⟩:=hc.exists_isMinOn ⟨t,⟨ht.le,leR⟩,bad⟩
  cId.continuousOn
 have hu0:0<u:=hu.1.lt_of_ne λ e↦h0.not_ge ((show 0≤f u from hu').trans_eq (argEq f e).symm)
 obtain⟨d,hd,hd'⟩:=hn u ⟨hu0,hu.2⟩ hu'
 obtain⟨r,hr,hs⟩:=((hd.tendsto_slope_zero_left.eventually (gtNhd hd')).and
  (evMem.mpr (Ioo_mem_nhdsLT (neg_lt_zero.mpr hu0)))).exists
 simp only[smEq] at hr
 have hy:u+r<u:=add_lt_of_neg_right _ hs.2
 have hbad:f (u+r)<0:=by
  by_contra! hh
  exact hy.not_ge (minIff.mp hmin (u+r)
   ⟨⟨by linarith only[hs.1],hy.le.trans hu.2⟩,hh⟩)
 exact hr.not_ge (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.2.le)
  (sub_nonpos.mpr (hbad.le.trans hu')))
private lemma hH {o:Orb}{m b:ℝ}(hp:o.p=b*(1-b)) (motion:Motion o m) (C r:ℝ):
  HD (λ u↦H o b m u-L o b u*C)
   (L o b r*o.U r-(1-b)*H o b m r-o.dq r*C) r:=by
 have h:=((((o.hv r).const_sub m).const_mul b).sub (o.ha r)).sub (o.hU r)
 apply(h.sub (((o.hq r).const_add b).mul_const C)).congr_deriv
 simp only[H,L,Orb.dq]
 rw[motion r,hp]
 ring
private lemma Hstart {o:Orb}{m b mid:ℝ}(hb:0<b) (hb':b≤1/2)
  (hp:o.p=b*(1-b)) (motion:Motion o m) (arcs:Arcs o mid)
  (hhi:∀t,o.x t/o.U t<m+1-b+1/8) (hv:0< o.v 0):
  H o b m 0<L o b 0*(m+1/8):=by
 have hs:0<1+o.q 0:=by linarith only[slope_lower o (b:=b) (by linarith) hp 0,hb']
 have hl:=posL hb' hp 0
 have hu:=posU o 0
 have h0:=up hp 0
 have he:=eqv hp motion 0
 rw[arcs.start,zeroAdd] at h0
 rw[arcs.start,addZ] at he
 have hh:=(divLt hu).mp (hhi 0)
 have hh':m+1-b+1/8<m+1/8+(1+o.q 0):=by
  unfold L at hl
  linarith
 have h:=hh.trans (mulLtR hh' hu)
 apply lt_of_mul_lt_mul_left _ hs.le
 unfold M at h0
 linarith only[he,h,mulP (mulP hs hl) hv,mulP hb hl,
  argEq (λ x:ℝ↦(m+1/8)*x) h0]
private lemma Hbound {o:Orb}{m b mid:ℝ}(hb:0<b) (hb':b≤1/2)
  (hp:o.p=b*(1-b)) (upper:m≤11*(1-b))
  (motion:Motion o m) (arcs:Arcs o mid)
  (hhi:∀t,o.x t/o.U t<m+1-b+1/8)
  (s1:∀t,o.dq t<(b+o.q t)*(m+1/8-(b+o.q t)))
  {t:ℝ}(ht:0<t) (rise:∀r∈Ioc 0 t,0< o.dq r):
  H o b m t<L o b t*max (m+1/8) (45/4*M o b t):=by
 let C:=max (m+1/8) (45/4*M o b t)
 have hmono:SMOn o.q (Icc 0 t):=by
  have cq:Cts o.q:=contIff.mpr λ u↦(o.hq u).continuousAt
  apply strictOnD (cvxIcc _ _) cq.continuousOn
  intro y hy
  rw[intIcc] at hy
  rw[show deriv o.q y=o.dq y from(o.hq y).deriv]
  exact rise y ⟨hy.1,hy.2.le⟩
 have hc:m+1/8≤C:=leMaxL _ _
 have h0:=Hstart hb hb' hp motion arcs hhi (vstart arcs ht rise)
 apply subN.mp
 apply avoid (f:=λ u↦H o b m u-L o b u*C) ht
  (subN.mpr (h0.trans_le (mulLeL hc (posL hb' hp 0).le)))
  (contIff.mpr λ u↦(hH hp motion C u).continuousAt)
 intro r hr hn
 refine⟨_,hH hp motion C r,?_⟩
 have hl:=posL hb' hp r
 have hm:=posM hb' hp r
 have hcl:0<1-b:=by linarith only[hb']
 have hw:=rise r hr
 have hL:L o b r<m+1/8:=
  subP.mp (posMulR (hw.trans (s1 r)) hl.le)
 have hM:M o b r≤M o b t:=by
  unfold M
  linarith only[hmono.monotoneOn ⟨hr.1.le,hr.2⟩ ⟨ht.le,leR⟩ hr.2]
 have htC:45/4*M o b r≤C:=
  (mulLeL hM (by norm_num:(0:ℝ)≤45/4)).trans (leMaxR _ _)
 have hlt:L o b r<(1-b)*(45/4):=by linarith only[hL,upper,hb']
 have hCM:L o b r*M o b r<(1-b)*C:=by
  linarith only[mulLtR hlt hm,mulLeL htC hcl.le]
 rw[up hp r]
 linarith only[mulLtL hCM hl,
  mulLtR (hL.trans_le hc) hw,mulLeL (subNN.mp hn) hcl.le]
private lemma algebra {s l a w v:ℝ}(hs:1/2<s) (hl:0<l)
  (ha:0<a) (has:a<s) (hw:0<w)
  (hv:(s*l+w)*(-v)<s*(s*l+w)+s*l*(45/4*a+1/8)):
  0<(3*(4*s-1)+2*v)*w+9*s*l*a:=by
 have hs':=ha.trans has
 have h1:0<s*l+w:=by positivity
 have h2:0<6*s-3:=by linarith
 have h3:0<4*s-3/2*a-1/4:=by linarith
 apply posMulR _ h1.le
 have he:
   (s*l+w)*((3*(4*s-1)+2*v)*w+9*s*l*a)=
   2*w*(s*(s*l+w)+s*l*(45/4*a+1/8)-(s*l+w)*(-v))+
   (6*s-3)*(s*l+w)*w+
   s*((2*w-3*l*a)^2+9*(s-a)*l^2*a+w*l*(4*s-3/2*a-1/4)):=by ring
 rw[he]
 have hz:=subP.mpr hv
 have hsa:=subP.mpr has
 positivity
private lemma velocity {o:Orb}{m b mid:ℝ}(hb:0<b) (hb':b≤1/2) (hp:o.p=b*(1-b))
  (hm:1<m) (upper:m≤11*(1-b)) (motion:Motion o m) (arcs:Arcs o mid)
  (hhi:∀t,o.x t/o.U t<m+1-b+1/8)
  (s1:∀t,o.dq t<(b+o.q t)*(m+1/8-(b+o.q t)))
  {t:ℝ}(ht:0<t) (rise:∀r∈Ioc 0 t,0< o.dq r):
  0<(3*(4*(1+o.q t)-1)+2*o.v t)*o.dq t+9*(1+o.q t)*L o b t*M o b t:=by
 have hs:1/2<1+o.q t:=by
  linarith only[slope_lower o (b:=b) (by linarith) hp t,hb']
 have hs':0<1+o.q t:=by linarith
 have hl:=posL hb' hp t
 have ha:=posM hb' hp t
 have has:M o b t<1+o.q t:=sub_lt_self _ hb
 apply algebra hs hl ha has (rise t ⟨ht,leR⟩)
 have hm':m≤45/4*(1+o.q t):=by
  unfold L at hl
  linarith only[hs,hl,upper]
 have hc:(1+o.q t)*max (m+1/8) (45/4*M o b t)≤
   b*m+(1+o.q t)*(45/4*M o b t+1/8):=by
  rw[mul_max_of_nonneg _ _ hs'.le]
  apply max_le
  ·have h:=mulLeR hm' ha.le
   unfold M at h⊢
   linarith only[h]
  ·linarith only[mulP hb (zeroLt.trans hm),hs']
 have hu:o.U t<(1+o.q t)*L o b t+o.dq t:=by
  linarith only[up hp t,mulLtL has hl]
 have hv:=Hbound hb hb' hp upper motion arcs hhi s1 ht rise
 linarith only[eqv hp motion t,o.posx t,mulLtL hu hs',
  mulLtL hv hs',mulLeR hc hl.le]
private lemma hP {o:Orb}(z:VarT o) (jet:PJet z) (t:ℝ):
  HD (λ u↦o.dq u*z.R u-3*z.D u)
   ((-3*(1+o.q t)*o.U t-2*(1+2*o.q t)*o.dq t)*z.R t+
    (3*(2+3*o.q t)-2*o.v t)*z.D t) t:=by
 apply(((o.hdq t).mul (Period.hR z jet.dy t)).sub ((z.hD t).const_mul 3)).congr_deriv
 have he:o.dq t*(o.dq t*z.vI t-o.a t*z.qI t)=
   o.dU t*z.R t-o.v t*z.D t:=by
  unfold VarT.D VarT.R
  linear_combination o.dq t*z.lin t
 simp only[Orb.ddq,Period.Rdot,Orb.dU] at*
 linear_combination 2*he
private lemma nonnegR {o:Orb}(z:VarT o) (t:ℝ):0≤z.R t:=by
 apply nnMulR _ (o.posE t)
 rw[z.cofactor]
 exact addNN (mulNN (sqNN _) (o.posW t).le)
  (mulNN (sqNN _) (z.posD t).le)
private lemma on_rise {o:Orb}{m b mid:ℝ}(z:VarT o) (hb:0<b) (hb':b≤1/2) (hp:o.p=b*(1-b))
  (hm:1<m) (upper:m≤11*(1-b)) (motion:Motion o m)
  (jet:PJet z) (arcs:Arcs o mid)
  (hhi:∀t,o.x t/o.U t<m+1-b+1/8)
  (s1:∀t,o.dq t<(b+o.q t)*(m+1/8-(b+o.q t)))
  {t:ℝ}(ht:t∈Ioc 0 o.T) (hw:0< o.dq t):
  o.dq t*z.R t<3*z.D t:=by
 have rise:=ascending arcs ht hw
 apply subN.mp
 apply avoid (f:=λ u↦o.dq u*z.R u-3*z.D u) ht.1 _
  (contIff.mpr λ u↦(hP z jet u).continuousAt)
 ·intro r hr hn
  refine⟨_,hP z jet r,?_⟩
  have hv:=velocity hb hb' hp hm upper motion arcs hhi s1 hr.1
   (λ u hu↦rise u ⟨hu.1,hu.2.trans hr.2⟩)
  have hs:0<1+o.q r:=by
   linarith only[slope_lower o (b:=b) (by linarith) hp r,hb']
  have hq:0<1+2*o.q r:=by
   linarith only[slope_lower o (b:=b) (by linarith) hp r,hb']
  have hd:=z.posD r
  have hu:=posU o r
  have hr':=rise r hr
  have hc:-3*(1+o.q r)*o.U r-2*(1+2*o.q r)*o.dq r<0:=by
   linarith only[mulP hs hu,mulP hq hr']
  have hA:=mulLeNL (subNN.mp hn) hc.le
  by_contra! bad
  have hx:=mulNN hr'.le bad
  rw[up hp r] at hA hx
  linarith only[hx,hA,mulP hv hd]
 ·rw[arcs.start,zero_mul]
  exact subN.mpr (mulP (by norm_num) (z.posD 0))
lemma three {o:Orb}{m b mid:ℝ}(z:VarT o) (hb:0<b) (hb':b≤1/2) (hp:o.p=b*(1-b))
  (hm:1<m) (upper:m≤11*(1-b)) (motion:Motion o m)
  (jet:PJet z) (arcs:Arcs o mid)
  (hhi:∀t,o.x t/o.U t<m+1-b+1/8)
  (s1:∀t,o.dq t<(b+o.q t)*(m+1/8-(b+o.q t)))
  (t:ℝ):o.dq t*z.R t<3*z.D t:=by
 have per:Per (λ u↦(o.dq u,z.R u,z.D u)) o.T:=by
  intro u
  simp only[VarT.D,VarT.R,Orb.dq,Orb.dU,o.perv u,o.perU u,
   o.perx u,o.perq u,z.perUI u,z.perqI u,jet.cy u]
 obtain⟨u,hu,he⟩:=per.exists_mem_Ioc o.posT t 0
 rw[zeroAdd] at hu
 simp only[Prod.mk.injEq] at he
 rw[he.1,he.2.1,he.2.2]
 rcases le_or_gt (o.dq u) 0 with h | h
 ·exact lt_of_le_of_lt (mulNP h (nonnegR z u))
   (mulP (by norm_num) (z.posD u))
 exact on_rise z hb hb' hp hm upper motion jet arcs hhi s1 hu h
lemma bound {o:Orb}{m b mid:ℝ}(z:VarT o) (hb:0<b) (hb':b≤1/2) (hp:o.p=b*(1-b))
  (hm:1<m) (upper:m≤11*(1-b)) (motion:Motion o m)
  (jet:PJet z) (arcs:Arcs o mid)
  (hhi:∀t,o.x t/o.U t<m+1-b+1/8)
  (s1:∀t,o.dq t<(b+o.q t)*(m+1/8-(b+o.q t)))
  (t:ℝ):o.dq t*z.R t<max 3 (1+o.q t+1/4)*z.D t:=
 (three z hb hb' hp hm upper motion jet arcs hhi s1 t).trans_le
  (mulLeR (leMaxL _ _) (z.posD t).le)
end Rise
end
section
namespace HG
def mass (a d:ℝ) (l n p:ℝ→ℝ) (t:ℝ):=l t+n t/d+p t/(a*d)
end HG
end
section
namespace HG
open Set MeasureTheory
structure PData (L μ ρ:ℝ) where
 A:ℝ
 a:ℝ
 h:ℝ
 d:ℝ
 s:ℝ
 r:ℝ
 T:ℝ
 u:ℝ→ℝ
 l:ℝ→ℝ
 n:ℝ→ℝ
 p:ℝ→ℝ
 ha:a=1/L
 hh:h=μ*a
 hd:d=a-9/10*h
 time:h*T=L*A
 hsr:s≤r
 hrs:r≤s+T
 hu:Cts u
 pos:∀t,0≤u t∧0<l t∧0≤n t∧0≤p t
 eqs:∀t,HD l (n t-h/10*l t) t∧HD n (p t-d*n t) t∧
  HD p (u t*l t-(a+h/10)*p t) t
 init:mass a d l n p s=1
 back:mass a d l n p (s+T)=ρ*Real.exp (9/10*h*T)
 lower:111/100+95/100*(1+μ)/L≤A
 area:(∫ t in s..r,u t)≤A
 wm:(∫ t in s..r,Real.exp (-(3/5)*t)*u t)≤111/10
 wp:(∫ t in s..r,Real.exp ((3/5)*t)*u t)≤6
 tail:∀t∈Icc r (s+T),u t≤h^3/100
namespace PData
lemma rates {L μ ρ:ℝ}(z:PData L μ ρ) (hL:11≤L) (hl:0<μ) (hu:μ≤1):
  0<z.h∧z.h≤z.a∧z.h/10≤z.d∧z.d<z.a:=by
 have ha:0<z.a:=z.ha.symm▸one_div_pos.mpr (by linarith)
 have hh:0<z.h:=z.hh.symm▸mulP hl ha
 have hha:z.h≤z.a:=by rw[z.hh]; exact mulLeOneL ha.le hu
 exact⟨hh,hha,by linarith[z.hd],by linarith[z.hd]⟩
lemma growth {L μ ρ:ℝ}(z:PData L μ ρ) (hL:11≤L) (hl:0<μ) (hu:μ≤1)
  (weighted:(∫ t in z.s..z.r,z.u t*z.l t)<z.A+51*Real.exp ((76/100)*z.A)):
  ρ*Real.exp (9/10*L*z.A)≤
   1+(z.A+51*Real.exp (76/100*z.A))/(z.a*z.d):=by
 obtain⟨hh,hha,hhd,_⟩:=z.rates hL hl hu
 have ha:=hh.trans_le hha
 have hd:0<z.d:=by linarith
 have ad:=mulP ha hd
 let f:=λ t↦z.u t*z.l t/(z.a*z.d)-z.h/10*(z.l t+z.p t/(z.a*z.d))
 have der (t:ℝ):HD (mass z.a z.d z.l z.n z.p) (f t) t:=by
  obtain⟨dl,dn,dp⟩:=z.eqs t
  apply((dl.add (dn.div_const z.d)).add (dp.div_const (z.a*z.d))).congr_deriv
  unfold f
  field_simp
  ring
 have lc:Cts z.l:=contIff.mpr λ x↦(z.eqs x).1.continuousAt
 have pc:Cts z.p:=contIff.mpr λ x↦(z.eqs x).2.2.continuousAt
 have cf:Cts f:=((z.hu.mul lc).div_const _).sub
  (cConst.mul (lc.add (pc.div_const _)))
 have mf (t:ℝ):0≤z.h/10*(z.p t/(z.a*z.d)):=
  mulNN (by positivity) (div_nonneg (z.pos t).2.2.2 ad.le)
 have mid:=intMono (μ:=volume) z.hsr
  (cf.intervalIntegrable _ _) (((z.hu.mul lc).div_const (z.a*z.d)).intervalIntegrable _ _)
  (λ t _↦by
   change f t≤z.u t*z.l t/(z.a*z.d)
   exact subLe _ (mulNN (by positivity)
    (addNN (z.pos t).2.1.le (div_nonneg (z.pos t).2.2.2 ad.le))))
 rw[intFTC (λ t _↦der t)
  (cf.intervalIntegrable _ _),z.init,intDiv] at mid
 have side:=intMono (μ:=volume) z.hrs
  (cf.intervalIntegrable _ _) (intConst (c:=(0:ℝ)))
  (λ t ht↦by
   have bound:z.u t≤z.h/10*(z.a*z.d):=by
    apply(z.tail t ht).trans
    have temp:=mulLeL (mulLe hha hhd (by positivity) ha.le)
     (show 0≤z.h/10 by positivity)
    linarith only[temp]
   have low:z.u t*z.l t/(z.a*z.d)≤z.h/10*z.l t:=by
    rw[divLe ad]
    linarith only[mulLeR bound (z.pos t).2.1.le]
   change f t≤0
   unfold f
   linarith only[low,mf t])
 rw[intFTC (λ t _↦der t)
  (cf.intervalIntegrable _ _),z.back,intC,smul_zero,
  mulA (9/10:ℝ),z.time,←mulA] at side
 simp only[Pi.mul_apply] at mid
 linarith only[mid,side,divLeR weighted.le ad.le]
end PData
end HG
end
section
namespace HG
open Set Real
namespace Volterra
private def A (d y:ℝ):=(1-exp (-d*y))/d
private def B (a d y:ℝ):=(A d y-A a y)/(a-d)
private lemma step {f g:ℝ→ℝ}(hf:∀y,HD f (g y) y)
  (hg:∀y,0≤y→0≤g y) {y:ℝ}(hy:0≤y):f 0≤f y:=by
 have m:MonotoneOn f (Icc 0 y):=by
  refine monoOnD (cvxIcc 0 y)
   (λ x _↦(hf x).continuousAt.continuousWithinAt)
   (λ x _↦(hf x).hasDerivWithinAt) ?_
  exact λ x hx↦hg x (intSub hx).1
 exact m ⟨leR,hy⟩ ⟨hy,leR⟩ hy
private lemma derivA {d:ℝ}(hd:0<d) (y:ℝ):
  HD (A d) (exp (-d*y)) y:=by
 apply((((dId y).const_mul (-d)).exp.const_sub 1).div_const d).congr_deriv
 field_simp
private lemma derivB {a d:ℝ}(hd:0<d) (hda:d<a) (y:ℝ):
  HD (B a d) (A d y-a*B a d y) y:=by
 have ha:=hd.trans hda
 have hs:=subP.mpr hda
 apply(((derivA hd y).sub (derivA ha y)).div_const (a-d)).congr_deriv
 unfold B A
 field_simp
 ring
private lemma acap {d:ℝ}(hd:0<d) (y:ℝ):A d y≤1/d:=
 divLeR (subLe _ (expP _).le) hd.le
private lemma alin {d:ℝ}(hd:0<d) (y:ℝ):A d y≤y:=by
 exact(divLe hd).mpr (by linarith only[oneExp (-d*y)])
private lemma slope {a d y:ℝ}(hd:0<d) (hda:d<a) (hy:0≤y):
  0≤A d y-a*B a d y:=by
 have ha:=hd.trans hda
 have hs:=subP.mpr hda
 have e:A d y-a*B a d y=(exp (-d*y)-exp (-a*y))/(a-d):=by
  unfold B A
  field_simp
  ring
 rw[e]
 exact div_nonneg (subNN.mpr (expLe.mpr (by nlinarith))) hs.le
private lemma bpos {a d y:ℝ}(hd:0<d) (hda:d<a) (hy:0≤y):
  0≤B a d y:=by
 have h:=step (derivB hd hda) (λ _ hx↦slope hd hda hx) hy
 simpa only[B,A,mulZ,expZ,sub_self,zeroDiv] using h
private lemma bcap {a d y:ℝ}(hd:0<d) (hda:d<a) (hy:0≤y):
  B a d y≤1/(a*d):=by
 have ha:=hd.trans hda
 have hi:=(subNN.mp (slope hd hda hy)).trans (acap hd y)
 rw[div_mul_eq_div_div_swap]
 exact(leDiv ha).mpr (by linarith only[hi])
private lemma quad {a d y:ℝ}(hd:0<d) (hda:d<a) (hy:0≤y):
  B a d y≤y^2/2:=by
 have der (x:ℝ):HD (λ t↦t^2/2-B a d t)
   (x-(A d x-a*B a d x)) x:=by
  apply((((dId x).pow 2).div_const 2).sub (derivB hd hda x)).congr_deriv
  ring
 have h:=step der (λ x hx↦subNN.mpr
  ((subLe _ (mulNN (hd.trans hda).le (bpos hd hda hx))).trans (alin hd x))) hy
 apply subNN.mp
 simpa[B,A] using h
lemma exp_kernel {y:ℝ}(hy:0≤y):y^2/2≤(76/100)*exp ((3/5)*y):=by
 have h:(3/10)*y≤exp ((3/10)*y-1):=by
  linarith only[oneExp ((3/10)*y-1)]
 have c:(1/2:ℝ)≤76/100*((3/10)^2*(exp 1)^2):=by
  nlinarith only[Real.exp_one_gt_d9]
 calc
  _=(1/2)*y^2:=by ring
  _≤(76/100*((3/10)^2*(exp 1)^2))*y^2:=
   mulLeR c (sqNN y)
  _=(76/100)*(exp 1)^2*((3/10)*y)^2:=by ring
  _≤(76/100)*(exp 1)^2*(exp ((3/10)*y-1))^2:=
   mulLeL (powLeL (by positivity) h 2) (by positivity)
  _=_:=by
   rw[mulA,sq,sq,←expAdd,←expAdd,←expAdd]
   ring_nf
end Volterra
open Volterra
lemma volterra {a d h s t:ℝ}{u l n p:ℝ→ℝ}
  (hd:0<d) (hda:d<a) (hh:0≤h) (hu:Cts u)
  (pos:∀t,0≤u t∧0<l t∧0≤n t∧0≤p t)
  (eqs:∀t,HD l (n t-h/10*l t) t∧HD n (p t-d*n t) t∧
   HD p (u t*l t-(a+h/10)*p t) t)
  (init:mass a d l n p s=1) (hst:s≤t):
  l t≤1+∫ x in s..t,(t-x)^2/2*(u x*l x):=by
 let F:=λ x↦l x+A d (t-x)*n x+B a d (t-x)*p x
 let G:=λ x↦B a d (t-x)*(u x*l x)-h/10*(l x+B a d (t-x)*p x)
 have der (x:ℝ):HD F (G x) x:=by
  obtain⟨dl,dn,dp⟩:=eqs x
  have dy:=(dId x).const_sub t
  have da:HD (λ z↦A d (t-z)) (d*A d (t-x)-1) x:=by
   apply((derivA hd (t-x)).comp x dy).congr_deriv
   unfold A
   field_simp
   ring
  have db:=(derivB hd hda (t-x)).comp x dy
  apply((dl.add (da.mul dn)).add (db.mul dp)).congr_deriv
  dsimp only[G,Function.comp_apply]
  ring
 have ht:F t=l t:=by simp[F,B,A]
 have hs:F s≤1:=by
  obtain⟨_,_,hn,hp⟩:=pos s
  apply leT _ init.le
  unfold F mass
  rw[div_eq_inv_mul,div_eq_inv_mul,←one_div,←one_div]
  exact addLe (addLe leR (mulLeR (acap hd _) hn))
   (mulLeR (bcap hd hda (subNN.mpr hst)) hp)
 have hl:Cts l:=contIff.mpr
  (λ x↦(eqs x).1.continuousAt)
 have cont:Cts (λ x↦(t-x)^2/2*(u x*l x)):=
  (((cConst.sub continuous_id').pow 2).div_const _).mul (hu.mul hl)
 have bound:F t-F s≤∫ x in s..t,(t-x)^2/2*(u x*l x):=by
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst
   (λ x _↦(der x).continuousAt.continuousWithinAt)
   (λ x _↦(der x).hasDerivWithinAt) (cont.integrableOn_Icc) ?_
  intro x hx
  obtain⟨ux,lx,_,px⟩:=pos x
  have hy:=subNN.mpr hx.2.le
  have bp:=bpos hd hda hy
  dsimp only[G]
  exact(subLe _ (by positivity)).trans
   (mulLeR (quad hd hda hy) (mulNN ux lx.le))
 rw[ht] at bound
 linarith only[bound,hs]
lemma volterra_exp {a d h s t:ℝ}{u l n p:ℝ→ℝ}
  (hd:0<d) (hda:d<a) (hh:0≤h) (hu:Cts u)
  (pos:∀t,0≤u t∧0<l t∧0≤n t∧0≤p t)
  (eqs:∀t,HD l (n t-h/10*l t) t∧HD n (p t-d*n t) t∧
   HD p (u t*l t-(a+h/10)*p t) t)
  (init:mass a d l n p s=1) (hst:s≤t):
  l t≤1+∫ x in s..t,(76/100)*Real.exp ((3/5)*(t-x))*(u x*l x):=by
 have hl:Cts l:=contIff.mpr
  (λ x↦(eqs x).1.continuousAt)
 have aux:Cts (λ x↦t-x):=cConst.sub continuous_id'
 have c₁:Cts (λ x↦(t-x)^2/2*(u x*l x)):=
  ((aux.pow 2).div_const _).mul (hu.mul hl)
 have c₂:Cts (λ x↦(76/100)*Real.exp ((3/5)*(t-x))*(u x*l x)):=
  (cConst.mul (Real.continuous_exp.comp (cConst.mul aux))).mul (hu.mul hl)
 refine(volterra hd hda hh hu pos eqs init hst).trans (addLe leR ?_)
 apply intMono hst
  (c₁.intervalIntegrable s t) (c₂.intervalIntegrable s t)
 intro x hx
 exact mulLeR (exp_kernel (subNN.mpr hx.2))
  (mulNN (pos x).1 (pos x).2.1.le)
end HG
end
section
namespace HG
open Set MeasureTheory Real
private lemma partial_bound {u:ℝ→ℝ}{s t r M:ℝ}
  (hu:Cts u) (pos:∀t,0≤u t)
  (ht:t≤r) (hm:(∫ x in s..r,u x)≤M):
  (∫ x in s..t,u x)≤M:=by
 rw[←intAdj
  (hu.intervalIntegrable s t) (hu.intervalIntegrable t r)] at hm
 exact(leAddR (intNN ht (λ x _↦pos x))).trans hm
lemma weighted_gronwall {u w f:ℝ→ℝ}{s t k:ℝ}
  (hu:Cts u) (hw:Cts w) (hf:Cts f)
  (pu:∀t,0≤u t) (pw:∀t,0≤w t)
  (hk:0≤k) (hst:s≤t)
  (bound:∀x∈Icc s t,f x≤w x+k*u x*(∫ y in s..x,f y)):
  (∫ x in s..t,f x)≤exp (k*(∫ x in s..t,u x))*(∫ x in s..t,w x):=by
 let A:=λ x↦∫ y in s..x,u y
 let B:=λ x↦∫ y in s..x,f y
 let F:=λ x↦exp (-(k*A x))*B x
 let H:=λ x↦exp (-(k*A x))*(f x-k*u x*B x)
 have dA (x:ℝ):HD A (u x) x:=
  intDer (hu.intervalIntegrable s x)
   (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
 have dB (x:ℝ):HD B (f x) x:=
  intDer (hf.intervalIntegrable s x)
   (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
 have cA:Cts A:=contIff.mpr λ x↦(dA x).continuousAt
 have cB:Cts B:=contIff.mpr λ x↦(dB x).continuousAt
 have cH:Cts H:=by unfold H; fun_prop
 have dF (x:ℝ):HD F (H x) x:=by
  apply((((dA x).const_mul k).neg.exp).mul (dB x)).congr_deriv
  simp only[H,Pi.neg_apply]
  ring
 have mono:(∫ x in s..t,H x)≤∫ x in s..t,w x:=by
  apply intMono hst (cH.intervalIntegrable s t)
   (hw.intervalIntegrable s t)
  intro x hx
  have ha:0≤A x:=intNN hx.1 (λ y _↦pu y)
  have he:exp (-(k*A x))≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (mulNN hk ha))
  exact(mulLeL (sub_le_iff_le_add.mpr (bound x hx)) (expNN _)).trans
   (mulLeOneL (pw x) he)
 rw[intFTC
  (λ x _↦dF x) (cH.intervalIntegrable s t)] at mono
 have hz:F s=0:=by simp[F,B]
 rw[hz,subZ] at mono
 change exp (-(k*A t))*B t≤_ at mono
 rw[exp_neg,inv_mul_le_iff₀ (expP _)] at mono
 exact mono
lemma wGrow {u l:ℝ→ℝ}{s r M:ℝ}
  (hu:Cts u) (hl:Cts l) (pos:∀t,0≤u t)
  (hsr:s≤r) (hm:(∫ t in s..r,u t)≤M)
  (wm:(∫ t in s..r,Real.exp (-(3/5)*t)*u t)≤111/10)
  (wp:(∫ t in s..r,Real.exp ((3/5)*t)*u t)≤6)
  (hv:∀t∈Set.Icc s r,l t≤1+∫ x in s..t,
   (76/100)*Real.exp ((3/5)*(t-x))*(u x*l x)):
  (∫ t in s..r,u t*l t)<M+51*Real.exp ((76/100)*M):=by
 let k:ℝ:=76/100
 let z:ℝ:=3/5
 let w:=λ x↦exp (-z*x)*u x
 let v:=λ x↦exp (z*x)*u x
 let f:=λ x↦w x*l x
 let H:=exp (k*M)*(111/10)
 have hk:0<k:=by unfold k; norm_num
 have cw:Cts w:=by unfold w; fun_prop
 have cv:Cts v:=by unfold v; fun_prop
 have cf:Cts f:=cw.mul hl
 have pw (x:ℝ):0≤w x:=mulNN (expNN _) (pos x)
 have pv (x:ℝ):0≤v x:=mulNN (expNN _) (pos x)
 have vol (t:ℝ) (ht:t∈Icc s r):
   l t≤1+k*exp (z*t)*(∫ x in s..t,f x):=by
  rw[←intCMul]
  refine(hv t ht).trans_eq (argEq (λ y:ℝ↦1+y) (intCongr ?_))
  intro x _
  change k*exp (z*(t-x))*(u x*l x)=k*exp (z*t)*(exp (-z*x)*u x*l x)
  rw[show z*(t-x)=z*t+-z*x by ring,expAdd]
  ring
 have bound (t:ℝ) (ht:t∈Icc s r):
   f t≤w t+k*u t*(∫ x in s..t,f x):=by
  refine(mulLeL (vol t ht) (pw t)).trans_eq ?_
  have he:exp (-z*t)*exp (z*t)=1:=by
   rw[←expAdd,show-z*t+z*t=0 by ring,expZ]
  unfold w
  linear_combination k*u t*(∫ x in s..t,f x)*he
 have grow (t:ℝ) (ht:t∈Icc s r):(∫ x in s..t,f x)≤H:=by
  refine(weighted_gronwall hu cw cf pos pw hk.le ht.1
   (λ x hx↦bound x ⟨hx.1,hx.2.trans ht.2⟩)).trans ?_
  exact mulLe (expLe.mpr (mulLeL
   (partial_bound hu pos ht.2 hm) hk.le)) (partial_bound cw pw ht.2 wm)
   (intNN ht.1 (λ x _↦pw x)) (expNN _)
 have hpt (t:ℝ) (ht:t∈Icc s r):u t*l t≤u t+(k*H)*v t:=by
  have h:=mulLeL (vol t ht) (pos t)
  have h':=mulLeL (grow t ht) (mulNN hk.le (pv t))
  unfold v at h'⊢
  linarith only[h,h']
 have c:Cts (λ x↦k*H*v x):=cConst.mul cv
 have hh:(∫ x in s..r,u x*l x)≤(∫ x in s..r,u x+k*H*v x):=
  intMono hsr ((hu.mul hl).intervalIntegrable s r)
   ((hu.add c).intervalIntegrable s r) hpt
 rw[intSum (hu.intervalIntegrable s r) (c.intervalIntegrable s r),
  intCMul] at hh
 refine hh.trans_lt (add_lt_add_of_le_of_lt hm ?_)
 have hH:0<H:=by unfold H; positivity
 refine(mulLeL wp (mulP hk hH).le).trans_lt ?_
 change k*H*6<51*exp (k*M)
 unfold H
 have hp:=expP (k*M)
 unfold k at hp⊢
 linarith only[hp]
end HG
end
section
namespace High
open Real Set MeasureTheory
private lemma log52:log 52<396/100:=by
 rw[log_lt_iff_lt_exp (by norm_num)]
 refine ltLe ?_ (sumExp (by norm_num) 10)
 simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
 norm_num
private lemma log11:log 11<24/10:=by
 rw[log_lt_iff_lt_exp (by norm_num)]
 refine ltLe ?_ (sumExp (by norm_num) 9)
 simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
 norm_num
private lemma log10:log 10<231/100:=by
 rw[log_lt_iff_lt_exp (by norm_num)]
 refine ltLe ?_ (sumExp (by norm_num) 8)
 simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
 norm_num
private lemma log_den {μ:ℝ}(hl:0≤μ) (hu:μ≤1):
  -(231/100)*μ≤log (1-9/10*μ):=by
 have h:=strictConcaveOn_log_Ioi.concaveOn.2
  (show(1:ℝ)∈Ioi (0:ℝ) from by norm_num)
  (show(1:ℝ)/10∈Ioi (0:ℝ) from by norm_num)
  (subNN.mpr hu) hl (subAdd (1:ℝ) μ)
 simp only[smEq,log_one,one_div,log_inv] at h
 rw[show(1-μ)*1+μ*(10:ℝ)⁻¹=1-9/10*μ by ring] at h
 linarith only[h,mulLeR log10.le hl]
lemma margin {L μ:ℝ}(hL:11≤L) (hl:0≤μ) (hu:μ≤1):
  65/100+3/2*(1-μ)<
   (9/10*L-76/100)*(111/100+95/100*(1+μ)/L)
    -2*log L+log (1-9/10*μ)-log 52:=by
 have pl:0<L:=by linarith only[hL]
 have hlL:=log_le_sub_one_of_pos (show 0<L/11 by positivity)
 rw[log_div pl.ne' (by norm_num)] at hlL
 have hs:457/550≤(9/10*L-76/100)/L:=by
  rw[leDiv pl]
  linarith only[hL]
 have hc:=mulLeR hs (show 0≤95/100*(1+μ) by positivity)
 rw[show(9/10*L-76/100)*(111/100+95/100*(1+μ)/L)=
  (9/10*L-76/100)*(111/100)+(9/10*L-76/100)/L*(95/100*(1+μ)) by ring]
 linarith only[hc,hlL,hL,hu,log_den hl hu,log11,log52]
lemma multiplier {L μ A ρ:ℝ}(hL:11≤L) (hl:0≤μ) (hu:μ≤1)
  (hA:111/100+95/100*(1+μ)/L≤A)
  (hg:ρ*exp (9/10*L*A)≤52*L^2/(1-9/10*μ)*exp (76/100*A)):
  ρ<1:=by
 have pl:0<L:=by linarith only[hL]
 have pd:0<1-9/10*μ:=by linarith only[hu]
 have u:=mulLeL hA (show 0≤9/10*L-76/100 by linarith only[hL])
 have he:52*L^2/(1-9/10*μ)*exp (76/100*A)<exp (9/10*L*A):=by
  rw[←log_lt_iff_lt_exp (by positivity),log_mul (by positivity) (expP _).ne',
   log_exp,log_div (by positivity) pd.ne',log_mul (by norm_num) (by positivity),log_pow]
  norm_num
  linarith only[margin hL hl hu,hu,u]
 exact lt_of_mul_lt_mul_right ((hg.trans_lt he).trans_eq (oneM _).symm) (expP _).le
lemma absorb {L μ A α h d:ℝ}(hL:11≤L) (hl:0≤μ)
  (hA:0≤A) (ha:α=1/L) (hh:h=μ*α) (hd:d=α-9/10*h):
  α*d+A<exp (76/100*A):=by
 have pl:0<L:=by linarith only[hL]
 have pa:0<α:=by rw[ha]; positivity
 have he:α≤1/11:=by
  rw[ha,divLe pl]
  linarith only[hL]
 have hd':d≤α:=by rw[hd,hh]; exact subLe _ (by positivity)
 have push:α*d≤(1/11:ℝ)*(1/11):=
  (mulLeL hd' pa.le).trans (mulLe he he pa.le (by norm_num))
 have hx:=quadratic_le_exp_of_nonneg (show 0≤76/100*A by positivity)
 linarith only[hx,push,sqNN (A-1/2),sqNN A]
lemma raw {L μ A ρ α h d:ℝ}(hL:11≤L) (hl:0≤μ) (hu:μ≤1)
  (hA:111/100+95/100*(1+μ)/L≤A)
  (ha:α=1/L) (hh:h=μ*α) (hd:d=α-9/10*h)
  (hg:ρ*exp (9/10*L*A)≤1+(A+51*exp (76/100*A))/(α*d)):
  ρ<1:=by
 have pl:0<L:=by linarith only[hL]
 have pd:0<1-9/10*μ:=by linarith only[hu]
 have pa:0≤A:=leT (by positivity) hA
 have had:α*d=(1-9/10*μ)/L^2:=by
  rw[hd,hh,ha]
  field_simp
 have pad:0<α*d:=by rw[had]; positivity
 apply multiplier hL hl hu hA
 apply hg.trans
 have eq:52*L^2/(1-9/10*μ)*exp (76/100*A)=
   52*exp (76/100*A)/(α*d):=by
  rw[had]
  field_simp
 rw[eq,leDiv pad,add_mul,divMul _ pad.ne']
 linarith only[absorb hL hl pa ha hh hd]
end High
end
section
namespace HG
lemma PData.stable {L μ ρ:ℝ}(z:PData L μ ρ) (hL:11≤L)
  (hl:0<μ) (hu:μ≤1):ρ<1:=by
 obtain⟨hh,_,hhd,hda⟩:=z.rates hL hl hu
 have hd:0<z.d:=by linarith
 have lc:Cts z.l:=contIff.mpr λ t↦(z.eqs t).1.continuousAt
 have step:=wGrow z.hu lc (λ t↦(z.pos t).1) z.hsr z.area z.wm z.wp
  (λ t ht↦volterra_exp hd hda hh.le z.hu z.pos z.eqs z.init ht.1)
 exact High.raw hL hl.le hu z.lower z.ha z.hh z.hd (z.growth hL hl hu step)
end HG
end
section
namespace High
open Real Set MeasureTheory
structure MData (u:ℝ→ℝ) (s₀ s₁:ℝ):Prop where
 cont:Cts u
 start:s₀≤-(3/2)
 finish:4≤s₁
 before:∀t∈Icc s₀ 0,u t≤65/100*min 1 (325/100*exp (79/100*t))
 center:∀t∈Icc 0 4,u t≤65/100*exp (-(175/1000)*t^2)
 late:∀t∈Icc 4 s₁,u t≤65/100*exp (-(28/10)-14/10*(t-4))
namespace MData
private lemma exp09:exp (9/10)<2461/1000:=by
 have h:=quadratic_le_exp_of_nonneg (show 0≤(1:ℝ)/10 by norm_num)
 rw[show(9:ℝ)/10=1-1/10 by norm_num,exp_sub,divLt (expP _)]
 linarith only[h,eUpper]
private lemma exp185:325/100<exp (237/200):=by
 refine ltLe ?_ (sumExp (by norm_num) 6)
 simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
 norm_num
private lemma exp_center:exp (18/35)<1675/1000:=by
 have h:(1624:ℝ)/1000<exp (17/35):=by
  refine ltLe ?_ (sumExp (by norm_num) 5)
  simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
  norm_num
 rw[show(18:ℝ)/35=1-17/35 by norm_num,exp_sub,divLt (expP _)]
 linarith only[h,eUpper]
private lemma exp_late:exp (-(2/5))<675/1000:=by
 have h:(149:ℝ)/100<exp (2/5):=by
  refine ltLe ?_ (sumExp (by norm_num) 4)
  simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
  norm_num
 rw[exp_neg,inv_lt_iff_one_lt_mul₀ (expP _)]
 linarith only[h]
private lemma expo {f:ℝ→ℝ}{a b C k:ℝ}
  (cf:Cts f) (hab:a≤b) (hk:k≠0)
  (h:∀t∈Icc a b,f t≤C*exp (k*t)):
  (∫ t in a..b,f t)≤C/k*exp (k*b)-C/k*exp (k*a):=by
 have cg:Cts (λ t↦C*exp (k*t)):=
  cConst.mul (cConst.mul cId).rexp
 have d (t:ℝ):HD (λ y↦C/k*exp (k*y)) (C*exp (k*t)) t:=by
  apply((((dId t).const_mul k).exp).const_mul (C/k)).congr_deriv
  field_simp
 apply(intMono hab (cf.intervalIntegrable a b)
  (cg.intervalIntegrable a b) h).trans_eq
 exact intFTC (λ t _↦d t) (cg.intervalIntegrable a b)
lemma upper {u:ℝ→ℝ}{s₀ s₁:ℝ}(d:MData u s₀ s₁) (t:ℝ) (ht:t∈Icc s₀ s₁):u t≤65/100:=by
 rcases le_total t 0 with h|h
 ·exact(d.before t ⟨ht.1,h⟩).trans (mul_le_of_le_one_right (by norm_num) (min_le_left _ _))
 rcases le_total t 4 with r|r
 ·apply(d.center t ⟨h,r⟩).trans
  exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr
   (mulNP (by norm_num) (sqNN _)))
 ·apply(d.late t ⟨r,ht.2⟩).trans
  exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith only[r]))
lemma minus {u:ℝ→ℝ}{s₀ s₁:ℝ}(d:MData u s₀ s₁):(∫ t in s₀..s₁,exp (-(3/5)*t)*u t)<111/10:=by
 let f:=λ t↦exp (-(3/5)*t)*u t
 have cf:Cts f:=(cConst.mul cId).rexp.mul d.cont
 have h₁:(∫ t in s₀..-(3/2),f t)≤65/100/(19/100)*exp (9/10):=by
  apply(expo (C:=65/100*(325/100)) (k:=19/100)
   cf d.start (by norm_num) ?_).trans
  ·have hx:=mulLeR exp185.le (expP (19/100*-(3/2))).le
   rw[←expAdd,show(237:ℝ)/200+19/100*-(3/2)=9/10 by norm_num] at hx
   linarith only[hx,expP (19/100*s₀)]
  ·intro t ht
   have hu:=(d.before t ⟨ht.1,ht.2.trans (by norm_num)⟩).trans
    (mulLeL (minLeR _ _) (by norm_num))
   apply(mulLeL hu (expP (-(3/5)*t)).le).trans_eq
   rw[show(19:ℝ)/100*t=-(3/5)*t+79/100*t by ring,expAdd]
   ring
 have h₂:(∫ t in-(3/2)..s₁,f t)≤65/100/(3/5)*exp (9/10):=by
  apply(expo (C:=65/100) (k:=-(3/5))
   cf (by linarith only[d.finish]) (by norm_num) ?_).trans
  ·rw[show-(3/5:ℝ)*-(3/2)=9/10 by norm_num]
   linarith only[expP (-(3/5)*s₁)]
  ·intro t ht
   rw[mulC (65/100:ℝ)]
   exact mulLeL (d.upper t ⟨d.start.trans ht.1,ht.2⟩) (expP _).le
 rw[←intAdj
  (cf.intervalIntegrable s₀ (-(3/2))) (cf.intervalIntegrable (-(3/2)) s₁)]
 linarith only[h₁,h₂,exp09]
lemma plus {u:ℝ→ℝ}{s₀ s₁:ℝ}(d:MData u s₀ s₁):(∫ t in s₀..s₁,exp (3/5*t)*u t)<6:=by
 let f:=λ t↦exp (3/5*t)*u t
 have cf:Cts f:=(cConst.mul cId).rexp.mul d.cont
 have h₁:(∫ t in s₀..0,f t)≤65/100/(3/5):=by
  apply(expo (C:=65/100) (k:=3/5)
   cf (by linarith only[d.start]) (by norm_num) ?_).trans
  ·rw[mulZ,expZ]
   linarith only[expP (3/5*s₀)]
  ·intro t ht
   rw[mulC (65/100:ℝ)]
   exact mulLeL (d.upper t ⟨ht.1,ht.2.trans
    (by linarith only[d.finish])⟩) (expP _).le
 have h₂:(∫ t in (0:ℝ)..4,f t)≤4*(65/100*exp (18/35)):=by
  let C:=65/100*exp (18/35)
  have hi:(∫ t in (0:ℝ)..4,f t)≤∫ _t in (0:ℝ)..4,C:=by
   apply intMono (by norm_num)
    (cf.intervalIntegrable _ _) intConst
   intro t ht
   apply(mulLeL (d.center t ht) (expP (3/5*t)).le).trans
   rw[mul_left_comm,←expAdd]
   exact mulLeL (expLe.mpr
    (by linarith only[sqNN (t-12/7)])) (by norm_num)
  simpa only[intC,subZ,smEq,C] using hi
 have h₃:(∫ t in (4:ℝ)..s₁,f t)≤65/100/(4/5)*exp (-(2/5)):=by
  apply(expo (C:=65/100*exp (28/10)) (k:=-(4/5))
   cf d.finish (by norm_num) ?_).trans
  ·have he:exp (28/10)*exp (-(4/5)*4)=exp (-(2/5)):=by
    rw[←expAdd]
    norm_num
   linarith only[he,mulP (expP (28/10)) (expP (-(4/5)*s₁))]
  ·intro t ht
   apply(mulLeL (d.late t ht) (expP (3/5*t)).le).trans_eq
   rw[mul_left_comm,←expAdd,mulA (65/100:ℝ),←expAdd]
   congr 2
   ring
 rw[←intAdj
  (cf.intervalIntegrable s₀ 0) (cf.intervalIntegrable 0 s₁),
  ←intAdj
   (cf.intervalIntegrable 0 4) (cf.intervalIntegrable 4 s₁)]
 linarith only[h₁,h₂,h₃,exp_center,exp_late]
end MData
end High
end
section
namespace High
open Real Set
private lemma exp_thirteen:exp (13/10)<373/100:=by
 have e:=expBound (by norm_num:(0:ℝ)≤1/10) (by norm_num)
 have h:exp (1/10)≤10/9:=by linarith only[e]
 have h':=powLeL (expP _).le h 3
 rw[show(13:ℝ)/10=1+(3:ℕ)*((1:ℝ)/10) by norm_num,expAdd,expNat]
 have he:exp 1≤2719/1000:=by linarith only[eUpper]
 exact lt_of_le_of_lt (mulLe he h' (pow_nonneg (expP _).le _) (by norm_num))
  (by norm_num)
private lemma exp_nine:exp (9/8)≤325/100:=by
 have e:=expBound (by norm_num:(0:ℝ)≤1/8) (by norm_num)
 rw[show(9:ℝ)/8=1+1/8 by norm_num,expAdd]
 have he:exp 1≤2719/1000:=by linarith only[eUpper]
 exact leT (mulLe he e (expP _).le (by norm_num)) (by norm_num)
private lemma exp_line {x:ℝ}(hx:0≤x) (hx':x≤13/10):
  exp x≤1+21/10*x:=by
 rcases hx.eq_or_lt with e|p
 ·rw[←e,expZ]
  norm_num
 have h:=convexOn_exp.secant_mono (mem_univ (0:ℝ)) (mem_univ x) (mem_univ (13/10))
  p.ne' (by norm_num) hx'
 rw[subZ,subZ,expZ,div_le_div_iff₀ p (by norm_num)] at h
 linarith only[h,mulLeR exp_thirteen.le hx]
private lemma growth {f d:ℝ→ℝ}{l r:ℝ}
  (h:l≤r) (df:∀x,HD f (d x) x)
  (hp:∀x∈Icc l r,0≤d x):f l≤f r:=by
 have cf:Cts f:=contIff.mpr λ x↦(df x).continuousAt
 have hm:=monoOnD (f':=d)
  (cvxIcc l r) cf.continuousOn
  (λ x _↦(df x).hasDerivWithinAt) (λ x hx↦hp x (intSub hx))
 exact hm ⟨leR,h⟩ ⟨h,leR⟩ h
private lemma log_deriv {u w:ℝ→ℝ}(hu:∀t,0<u t)
  (du:∀t,HD u ((1-w t)*u t) t) (x:ℝ):
  HD (λ y↦log (u y)) (1-w x) x:=by
 apply((du x).log (hu x).ne').congr_deriv
 exact mulDivR _ (hu x).ne'
private lemma early {u v w:ℝ→ℝ}{σ h:ℝ}(hh:0<h) (hu:∀t,0<u t) (hv:∀t,0≤v t)
  (du:∀t,HD u ((1-w t)*u t) t)
  (dw:∀t,HD w (v t-h*w t) t)
  (hσ:w σ=1/10) {t:ℝ}(ht:t∈Icc (σ-(13/10)/h) σ):
  log (u t)≤log (u σ)+79/100*(t-σ):=by
 have bound (y:ℝ) (hy:y≤σ):w y≤exp (h*(σ-y))/10:=by
  have der (x:ℝ):HD (λ r↦exp (h*(r-y))*w r)
    (exp (h*(x-y))*v x) x:=by
   apply(((((dId x).sub_const y).const_mul h).exp).mul (dw x)).congr_deriv
   ring
  have h':=growth hy der (λ x _↦mulNN (expP _).le (hv x))
  rw[sub_self,mulZ,expZ,oneM,hσ] at h'
  linarith only[h']
 have der (x:ℝ):HD
   (λ r↦log (u r)-r-exp (h*(σ-r))/(10*h))
   (exp (h*(σ-x))/10-w x) x:=by
  apply(((log_deriv hu du x).sub (dId x)).sub
   (((((dId x).const_sub σ).const_mul h).exp).div_const (10*h))).congr_deriv
  field_simp
  ring
 have h':=growth ht.2 der (λ x hx↦subNN.mpr (bound x hx.2))
 rw[sub_self,mulZ,expZ] at h'
 have he:=exp_line (mulNN hh.le (subNN.mpr ht.2))
  ((mulC _ _).trans_le ((leDiv hh).mp (by linarith only[ht.1])))
 have hd:0<10*h:=by positivity
 have hc:exp (h*(σ-t))/(10*h)≤1/(10*h)+21/100*(σ-t):=by
  rw[divLe hd,add_mul,divMul _ hd.ne']
  linarith only[he]
 linarith only[h',hc]
private lemma final_rise {u v w:ℝ→ℝ}{σ h:ℝ}(hu:∀t,0<u t)
  (du:∀t,HD u ((1-w t)*u t) t)
  (dw:∀t,HD w (v t-h*w t) t)
  (h0:w 0=1)
  (hr:∀t∈Icc σ 0,w t∈Icc (1/10) 1∧68/100*(w t-5/100)≤v t-h*w t)
  {t:ℝ}(ht:t∈Icc σ 0):
  log (u t)≤log (u 0)∧log (u t)≤log (u 0)+9/8+79/100*t:=by
 have hsub:Icc t 0⊆Icc σ 0:=Icc_subset_Icc_left ht.1
 have der (x:ℝ):HD
   (λ y↦log (u y)-79/100*y+5/4*w y)
   (21/100-w x+5/4*(v x-h*w x)) x:=by
  apply(((log_deriv hu du x).sub ((dId x).const_mul (79/100))).add
   ((dw x).const_mul (5/4))).congr_deriv
  ring
 refine⟨growth (f:=λ y↦log (u y)) ht.2 (log_deriv hu du)
  (λ x hx↦subNN.mpr (hr x (hsub hx)).1.2),?_⟩
 have h':=growth ht.2 der (by
  intro x hx
  obtain⟨hw,hv⟩:=hr x (hsub hx)
  linarith only[hw.2,hv])
 rw[h0] at h'
 linarith only[h',(hr t ht).1.1]
lemma before {u v w:ℝ→ℝ}{σ h s₀:ℝ}(hh:0<h) (hs:σ≤0) (hs₀:σ-(13/10)/h≤s₀)
  (hu:∀t,0<u t) (hv:∀t,0≤v t)
  (du:∀t,HD u ((1-w t)*u t) t)
  (dw:∀t,HD w (v t-h*w t) t)
  (hc:u 0≤65/100) (h0:w 0=1) (hσ:w σ=1/10)
  (hr:∀t∈Icc σ 0,w t∈Icc (1/10) 1∧68/100*(w t-5/100)≤v t-h*w t):
  ∀t∈Icc s₀ 0,u t≤65/100*min 1 (325/100*exp (79/100*t)):=by
 intro t ht
 have hlog:log (u t)≤log (u 0)∧log (u t)≤log (u 0)+9/8+79/100*t:=by
  rcases le_total σ t with ht'|ht'
  ·exact final_rise hu du dw h0 hr ⟨ht',ht.2⟩
  have he:=early hh hu hv du dw hσ (t:=t) ⟨hs₀.trans ht.1,ht'⟩
  have hr':=final_rise hu du dw h0 hr (t:=σ) ⟨leR,hs⟩
  exact⟨by linarith only[he,ht',hr'.1],by linarith only[he,hr'.2]⟩
 rw[mul_min_of_nonneg _ _ (by norm_num:(0:ℝ)≤65/100),mul_one]
 apply le_min (((log_le_log_iff (hu t) (hu 0)).mp hlog.1).trans hc)
 have e:=(log_le_iff_le_exp (hu t)).mp hlog.2
 rw[expAdd,expAdd,exp_log (hu 0),mulA] at e
 exact e.trans (mulLe hc (mulLeR exp_nine (expP _).le)
  (mulP (expP _) (expP _)).le (by norm_num))
end High
end
section
namespace High.MData
open Real Set
private lemma cubic_growth {x:ℝ}(hx:11≤x):
  (6*x)^3<exp (x+7/4):=by
 have h1:66<exp (17/4):=by
  have he:27/10<exp 1:=by linarith only[exp_one_gt_d9]
  have h4:=powLeL (by norm_num:(0:ℝ)≤27/10) he.le 4
  rw[show(17:ℝ)/4=(4:ℕ)*(1:ℝ)+1/4 by norm_num,expAdd,expNat]
  exact ltLe (by norm_num:(66:ℝ)<(27/10)^4*(1/4+1))
   (mulLe h4 (oneExp (1/4)) (by norm_num) (by positivity))
 have h2:6*x<exp ((x+7/4)/3):=by
  rw[show(x+7/4)/3=17/4+(x-11)/3 by ring,expAdd]
  have ht:=mulLtR h1 (expP ((x-11)/3))
  linarith only[hx,ht,oneExp ((x-11)/3)]
 rw[show x+7/4=(3:ℕ)*((x+7/4)/3) by norm_num; ring,expNat]
 exact pow_lt_pow_left₀ h2 (by linarith only[hx]) (by norm_num)
private lemma endpoint {h a C:ℝ}(hh:0<h) (hu:h≤1/11)
  (hc:0≤C) (hc':C≤216/100) (ha:a≤-(1/h+7/4)):
  C*exp a≤h^3/100:=by
 have high:11≤1/h:=(leDiv hh).mpr (by linarith only[hu])
 have big:216<h^3*exp (1/h+7/4):=by
  refine lt_of_eq_of_lt ?_ (mulLtL (cubic_growth high) (powP hh 3))
  field_simp
  ring
 refine(mulLeL (expLe.mpr ha) hc).trans ?_
 rw[exp_neg,←div_eq_mul_inv,divLe (expP _)]
 linarith only[big,hc']
lemma tail {u:ℝ→ℝ}{s₀ s₁ h T:ℝ}(d:MData u s₀ s₁)
  (hh:0<h) (hu:h≤1/11)
  (hs:s₀≤-2-(13/10)/h) (hr:(11/10)/h≤s₁)
  (back:u (s₀+T)=u s₀) (single:∀t∈Ioo 0 T,¬ LMax u t):
  ∀t∈Icc s₁ (s₀+T),u t≤h^3/100:=by
 have high:11≤1/h:=(leDiv hh).mpr (by linarith only[hu])
 rw[show(13/10)/h=13/10*(1/h) by ring] at hs
 rw[show(11/10)/h=11/10*(1/h) by ring] at hr
 have left:u (s₀+T)≤h^3/100:=by
  rw[back]
  refine(d.before _ ⟨leR,by linarith only[d.start]⟩).trans ?_
  refine(mulLeL (minLeR _ _) (by norm_num)).trans ?_
  rw[←mulA]
  exact endpoint hh hu (by norm_num) (by norm_num) (by linarith only[high,hs])
 have right:u s₁≤h^3/100:=
  (d.late _ ⟨d.finish,leR⟩).trans
   (endpoint hh hu (by norm_num) (by norm_num) (by linarith only[high,hr]))
 intro t ht
 obtain⟨x,hx,hm⟩:=ccIcc.exists_isMaxOn ⟨t,ht⟩ d.cont.continuousOn
 refine(hm ht).trans ?_
 rcases hx.1.eq_or_lt with eq | h₁
 ·rwa[←eq]
 rcases hx.2.eq_or_lt with eq | h₂
 ·rwa[eq]
 exact(single x ⟨by linarith only[d.finish,h₁],by linarith only[d.start,h₂]⟩
  (hm.isLocalMax (Icc_mem_nhds h₁ h₂))).elim
end High.MData
end
section
namespace HG
open Set Real
private lemma compare {f g:ℝ→ℝ}{s t:ℝ}(hst:s≤t)
  (hf:∀y,HD f (g y) y)
  (hg:∀y∈Icc s t,0≤g y):f s≤f t:=by
 have m:MonotoneOn f (Icc s t):=by
  refine monoOnD (cvxIcc s t)
   (λ x _↦(hf x).continuousAt.continuousWithinAt)
   (λ x _↦(hf x).hasDerivWithinAt) ?_
  exact λ x hx↦hg x (intSub hx)
 exact m ⟨leR,hst⟩ ⟨hst,leR⟩ hst
private lemma decay {u w F G:ℝ→ℝ}{s t:ℝ}(hst:s≤t)
  (du:∀y,HD u ((1-w y)*u y) y)
  (pu:∀y,0≤u y)
  (dF:∀y,HD F (G y) y)
  (hw:∀y∈Icc s t,1+G y≤w y):
  u t≤u s*exp (F s-F t):=by
 let g:=λ x↦(w x-1-G x)*u x*exp (F x)
 have D (x:ℝ):HD (λ z↦-(u z*exp (F z))) (g x) x:=by
  apply((du x).mul (dF x).exp).neg.congr_deriv
  unfold g
  ring
 have H:=compare hst D (λ x hx↦mulNN
  (mulNN (by linarith only[hw x hx]) (pu x)) (expNN _))
 rw[exp_sub,←mulDivA,leDiv (expP _)]
 exact neg_le_neg_iff.mp H
lemma pulse_decay_of_lower {s₁:ℝ}{u w:ℝ→ℝ}
  (du:∀t,HD u ((1-w t)*u t) t)
  (pu:∀t,0≤u t) (uc:u 0≤65/100)
  (early:∀t∈Icc (0:ℝ) 4,1+35/100*t≤w t)
  (late:∀t∈Icc (4:ℝ) s₁,24/10≤w t):
  (∀t∈Icc (0:ℝ) 4,u t≤65/100*exp (-(175/1000)*t^2))∧
  (∀t∈Icc (4:ℝ) s₁,u t≤65/100*exp (-(28/10)-14/10*(t-4))):=by
 have dF (x:ℝ):HD (λ y↦(175/1000)*y^2) (35/100*x) x:=by
  apply(((dId x).pow 2).const_mul (175/1000)).congr_deriv
  ring
 have H (t:ℝ) (ht:t∈Icc (0:ℝ) 4):u t≤65/100*exp (-(175/1000)*t^2):=by
  refine(decay ht.1 du pu dF (λ x hx↦early x ⟨hx.1,hx.2.trans ht.2⟩)).trans ?_
  convert mulLeR uc (expNN (-(175/1000)*t^2)) using 1
  ring_nf
 refine⟨H,?_⟩
 intro t ht
 have dG (x:ℝ):HD (λ y↦(14/10)*y) (14/10) x:=by
  simpa using(dId x).const_mul (14/10:ℝ)
 have bound (x:ℝ) (hx:x∈Icc (4:ℝ) t):1+(14/10)≤w x:=by
  linarith only[late x ⟨hx.1,hx.2.trans ht.2⟩]
 refine(decay ht.1 du pu dG bound).trans
  ((mulLeR (H 4 ⟨by norm_num,leR⟩) (expNN _)).trans_eq ?_)
 rw[mulA,←expAdd]
 ring_nf
namespace Response
private lemma short_exp {x:ℝ}(hx:0≤x) (hu:x≤4/11):
  exp x≤1+11/8*x:=by
 have h₁:exp (x/2)≤1+11/18*x:=by
  refine(expBound (by positivity) (by linarith)).trans ?_
  rw[divLe (by linarith:0<1-x/2)]
  nlinarith only[mulLeL hu hx]
 have h₂:=powLeL (expNN _) h₁ 2
 rw[sq,←expAdd,add_halves] at h₂
 nlinarith only[h₂,mulLeL hu hx,hx]
private lemma med_exp:exp (11/10)≤31/10:=by
 rw[show(11/10:ℝ)=1+1/10 by norm_num,expAdd]
 have b:=expBound (x:=1/10) (by norm_num) (by norm_num)
 exact(mulLe eUpper.le b (expNN _) (by norm_num)).trans (by norm_num)
private def A (k y:ℝ):=if k=0 then y else (1-exp (-k*y))/k
private lemma derivA (k y:ℝ):HD (A k) (exp (-k*y)) y:=by
 unfold A
 by_cases hk:k=0
 ·simpa[hk] using dId y
 simp only[if_neg hk]
 apply((((dId y).const_mul (-k)).exp.const_sub 1).div_const k).congr_deriv
 field_simp
private lemma along {k y:ℝ}(hk:0≤k) (hy:0≤y):
  exp (-k*y)*(1+655/1000*y)≤1+655/1000*A k y:=by
 have h₁:=exp_le_one_iff.mpr (by nlinarith:-k*y≤0)
 have h₂:exp (-k*y)*y≤A k y:=by
  rcases hk.eq_or_lt with e|p
  ·simp[A,←e]
  have h:=mulLeL (oneExp (k*y)) (expNN (-k*y))
  rw[←expAdd,show-k*y+k*y=0 by ring,expZ] at h
  rw[A,if_neg p.ne',leDiv p]
  linarith only[h]
 linarith only[h₁,h₂]
private lemma long {k y:ℝ}(hk:0≤k) (hy:0≤y):
  y/(1+k*y)≤A k y:=by
 rcases hk.eq_or_lt with e|p
 ·simp[A,←e]
 have h:=mulLeL (oneExp (k*y)) (expNN (-k*y))
 rw[←expAdd,show-k*y+k*y=0 by ring,expZ] at h
 rw[A,if_neg p.ne',div_le_div_iff₀ (by positivity) p]
 linarith only[h]
private def J (a h t:ℝ):=1+655/1000*A (a-h) t
private lemma dj (a h t:ℝ):
  HD (J a h) (655/1000*exp (-(a-h)*t)) t:=
 ((derivA (a-h) t).const_mul _).const_add _
private lemma first {a h:ℝ}(hh:0<h) (hha:h≤a) (ha:a≤1/11)
  (t:ℝ) (ht:t∈Icc (0:ℝ) 4):
  (1+35/100*t)*exp (h*t)≤J a h t:=by
 have ht0:=ht.1
 have hi:=mulLeR ha ht0
 have he:exp (a*t)≤1+t/8:=by
  have a0:=hh.trans_le hha
  exact(short_exp (by positivity) (by linarith only[hi,ht.2])).trans
   (by linarith only[hi])
 have h₁:(1+35/100*t)*exp (a*t)≤1+655/1000*t:=by
  refine(mulLeL he (by positivity:(0:ℝ)≤1+35/100*t)).trans ?_
  nlinarith only[ht0,mulLeL ht.2 ht0]
 refine leT ?_ (along (subNN.mpr hha) ht0)
 refine leT ?_ (mulLeL h₁ (expNN _))
 rw[←mulA,mulC (exp _),mulA,←expAdd]
 exact le_of_eq (by ring_nf)
private lemma last {a h s:ℝ}(hh:0<h) (hha:h≤a) (ha:a≤1/11)
  (hs:s=(11/10)/h):
  24/10*exp (h*s)≤J a h s:=by
 have s0:0≤s:=by rw[hs]; positivity
 have hst:h*s=11/10:=by rw[hs,mulDiv _ hh.ne']
 have hk:=subNN.mpr hha
 have h₁:11≤s/(1+(a-h)*s):=by
  rw[leDiv (by positivity)]
  linarith only[hst,mulLeR ha s0]
 unfold J
 rw[hst]
 linarith only[h₁.trans (long hk s0),med_exp]
private lemma de (a y:ℝ):HD (λ x↦exp (a*x)) (exp (a*y)*a) y:=by
 simpa using((dId y).const_mul a).exp
private lemma later {a h s:ℝ}(hh:0<h) (hha:h≤a) (ha:a≤1/11)
  (hs:s=(11/10)/h) (t:ℝ) (ht:t∈Icc (4:ℝ) s):
  24/10*exp (h*t)≤J a h t:=by
 let f:=λ y↦J a h y-24/10*exp (h*y)
 let g:=λ y↦655/1000*exp (-(a-h)*y)-24/10*(exp (h*y)*h)
 have df (y:ℝ):HD f (g y) y:=(dj a h y).sub ((de h y).const_mul _)
 have anti:Antitone g:=by
  intro x y hxy
  exact sub_le_sub
   (mulLeL (expLe.mpr
    (mulLeNL hxy (by linarith))) (by norm_num))
   (mulLeL (mulLeR
    (expLe.mpr (mulLeL hxy hh.le)) hh.le) (by norm_num))
 apply subNN.mp
 rcases le_total 0 (g t) with h|h
 ·have h₀:0≤f 4:=by
   unfold f
   linarith only[first hh hha ha 4 ⟨by norm_num,leR⟩]
  exact h₀.trans (compare ht.1 df (λ _ hy↦h.trans (anti hy.2)))
 ·have h₁:0≤f s:=subNN.mpr (last hh hha ha hs)
  have h₂:=compare ht.2 (λ y↦(df y).neg)
   (λ _ hy↦neg_nonneg.mpr ((anti hy.1).trans h))
  exact h₁.trans (neg_le_neg_iff.mp h₂)
private lemma lower {a h:ℝ}{u v w:ℝ→ℝ}
  (dv:∀t,HD v (u t-a*v t) t)
  (dw:∀t,HD w (v t-h*w t) t)
  (pu:∀t,0≤u t)
  (vc:655/1000≤v 0) (wc:w 0=1)
  {t:ℝ}(ht:0≤t):J a h t≤w t*exp (h*t):=by
 have derV (x:ℝ):HD (λ z↦v z*exp (a*z)) (u x*exp (a*x)) x:=by
  apply((dv x).mul (de a x)).congr_deriv
  ring
 have hv (x:ℝ) (hx:0≤x):655/1000≤v x*exp (a*x):=by
  have c:=compare hx derV (λ y _↦mulNN (pu y) (expNN _))
  exact vc.trans (by simpa using c:v 0≤v x*exp (a*x))
 let F:=λ x↦w x*exp (h*x)-J a h x
 let G:=λ x↦v x*exp (h*x)-655/1000*exp (-(a-h)*x)
 have derW (x:ℝ):HD F (G x) x:=by
  apply(((dw x).mul (de h x)).sub (dj a h x)).congr_deriv
  unfold G
  ring
 have pos (x:ℝ) (hx:x∈Icc 0 t):0≤G x:=by
  have hx':=mulLeR (hv x hx.1) (expNN (-(a-h)*x))
  rw[mulA (v x),←expAdd,show a*x+-(a-h)*x=h*x by ring] at hx'
  exact subNN.mpr hx'
 have h₀:F 0=0:=by simp[F,J,A,wc]
 exact subNN.mp (h₀▸compare ht derW pos)
end Response
lemma pulse_decay {a h s₁:ℝ}{u v w:ℝ→ℝ}
  (hh:0<h) (hha:h≤a) (ha:a≤1/11) (hs:s₁=(11/10)/h)
  (eqs:∀t,HD u ((1-w t)*u t) t∧HD v (u t-a*v t) t∧
   HD w (v t-h*w t) t)
  (pos:∀t,0≤u t∧0≤v t∧0≤w t)
  (uc:u 0≤65/100) (vc:655/1000≤v 0) (wc:w 0=1):
  (∀t∈Icc (0:ℝ) 4,u t≤65/100*exp (-(175/1000)*t^2))∧
  (∀t∈Icc (4:ℝ) s₁,u t≤65/100*exp (-(28/10)-14/10*(t-4))):=by
 have low:=λ {t:ℝ}(ht:0≤t)↦Response.lower
  (λ x↦(eqs x).2.1) (λ x↦(eqs x).2.2) (λ x↦(pos x).1) vc wc ht
 refine pulse_decay_of_lower (λ t↦(eqs t).1) (λ t↦(pos t).1) uc ?_ ?_
 ·intro t ht
  exact(mulLeIffL (expP _)).mp
   ((Response.first hh hha ha t ht).trans (low ht.1))
 ·intro t ht
  exact(mulLeIffL (expP _)).mp
   ((Response.later hh hha ha hs t ht).trans (low (by linarith only[ht.1])))
lemma after {a h:ℝ}{u v w:ℝ→ℝ}
  (hh:0<h) (hha:h≤a) (ha:a≤1/11)
  (eqs:∀t,HD u ((1-w t)*u t) t∧HD v (u t-a*v t) t∧
   HD w (v t-h*w t) t)
  (pos:∀t,0≤u t∧0≤v t∧0≤w t)
  (vc:655/1000≤v 0) (wc:w 0=1):
  ∀t∈Icc (0:ℝ) 3,1≤w t:=by
 intro t ht
 have low:=Response.lower (λ x↦(eqs x).2.1) (λ x↦(eqs x).2.2)
  (λ x↦(pos x).1) vc wc ht.1
 have bound:=(Response.first hh hha ha t ⟨ht.1,ht.2.trans (by norm_num)⟩).trans low
 exact leT (by linarith only[ht.1]) ((mulLeIffL (expP _)).mp bound)
end HG
end
section
namespace HG
structure Minors (b T ρ:ℝ) (X:ℝ→ℝ) where
 x:ℝ→ℝ
 n:ℝ→ℝ
 r:ℝ→ℝ
 pos:∀t,0<x t∧0≤n t∧0≤r t
 eqs:∀t,HD x (n t-b*x t) t∧
  HD n (r t-(1-b)*n t) t∧
  HD r (b*(1-b)*X t*x t-r t) t
 per:∀t,x (t+T)=ρ*x t∧n (t+T)=ρ*n t∧r (t+T)=ρ*r t
namespace Minors
lemma shift {b m T ρ:ℝ}{X:ℝ→ℝ}(z:Minors b T ρ X) (hm:0<m) (hb:0<b) (ho:b≤1-b) (hx:∀t,0<X t) (s:ℝ):
  let a:=(1-b)/m
  let h:=b/m
  let d:=a-9/10*h
  let u:=λ t↦b*(1-b)*X (t/m)/m^3
  ∃l n p:ℝ→ℝ,(∀t,0≤u t∧0<l t∧0≤n t∧0≤p t)∧
   (∀t,HD l (n t-h/10*l t) t∧HD n (p t-d*n t) t∧
    HD p (u t*l t-(a+h/10)*p t) t)∧
   mass a d l n p s=1∧mass a d l n p (s+m*T)=ρ*Real.exp (9/10*h*(m*T)):=by
 intro a h d u
 have hc:=hb.trans_le ho
 have ha:0<a:=divP hc hm
 have hh:0<h:=divP hb hm
 have hd:0<d:=by
  have le:h≤a:=divLeR ho hm.le
  unfold d
  linarith only[le,hh]
 let K:=z.x (s/m)+(z.n (s/m)/m)/d+(z.r (s/m)/m^2)/(a*d)
 have hk:0<K:=by
  obtain⟨px,pn,pr⟩:=z.pos (s/m)
  unfold K
  positivity
 let w:=λ t:ℝ↦Real.exp (9/10*h*(t-s))/K
 have hw (t:ℝ):0<w t:=divP (expP _) hk
 have dw (t:ℝ):HD w (9/10*h*w t) t:=by
  apply((((dId t).sub_const s).const_mul (9/10*h)).exp.div_const K).congr_deriv
  unfold w
  ring
 let l:=λ t↦w t*z.x (t/m)
 let n:=λ t↦w t*(z.n (t/m)/m)
 let p:=λ t↦w t*(z.r (t/m)/m^2)
 refine⟨l,n,p,?_,?_,?_,?_⟩
 ·intro t
  obtain⟨px,pn,pr⟩:=z.pos (t/m)
  exact⟨(divP (mulP (mulP hb hc) (hx _)) (powP hm 3)).le,
   mulP (hw t) px,mulNN (hw t).le (div_nonneg pn hm.le),
   mulNN (hw t).le (div_nonneg pr (sqNN m))⟩
 ·intro t
  obtain⟨dx,dn,dr⟩:=z.eqs (t/m)
  have dt:=(dId t).div_const m
  refine⟨?_,?_,?_⟩
  ·apply((dw t).mul (dx.comp t dt)).congr_deriv
   dsimp only[l,n,h,Function.comp_apply]
   ring
  ·apply((dw t).mul ((dn.comp t dt).div_const m)).congr_deriv
   dsimp only[n,p,d,a,h,Function.comp_apply]
   ring
  ·apply((dw t).mul ((dr.comp t dt).div_const (m^2))).congr_deriv
   dsimp only[p,l,u,a,h,Function.comp_apply]
   ring
 ·calc
   mass a d l n p s=w s*K:=by
    dsimp only[mass,l,n,p,K]
    ring
   _=1:=by
    unfold w
    rw[sub_self,mulZ,expZ,divMul _ hk.ne']
 ·calc
   mass a d l n p (s+m*T)=ρ*(w (s+m*T)*K):=by
    obtain⟨ex,en,er⟩:=z.per (s/m)
    dsimp only[mass,l,n,p,K]
    rw[add_div,mulDivL _ hm.ne',ex,en,er]
    ring
   _=_:=by
    unfold w
    rw[add_sub_cancel_left,divMul _ hk.ne']
end Minors
open Function Set Filter Topology
structure FC (a h T:ℝ) (u v w:Fn):Prop where
 pos:∀t,0<u t∧0<v t∧0<w t
 du:∀t,HD u ((1-w t)*u t) t
 dv:∀t,HD v (u t-a*v t) t
 dw:∀t,HD w (v t-h*w t) t
 pu:Per u T
 pv:Per v T
 pw:Per w T
 posT:0<T
 crest:∀t,u t≤u 0
 w0:w 0=1
 single:∀t∈Ioo 0 T,¬ LMax u t
 area:∀s:ℝ,(∫ t in s..(s+T),u t)=h*T*a
 swing:∃l,l<0∧0<l+T∧w l=1∧
  (∀t∈Ioo l 0,w t<1)∧(∀t∈Ioo 0 (l+T),1<w t)
private lemma all_area {u v w:Fn}{a h T:ℝ}(hu:∀t,0<u t)
  (du:∀t,HD u ((1-w t)*u t) t)
  (dv:∀t,HD v (u t-a*v t) t)
  (dw:∀t,HD w (v t-h*w t) t)
  (pu:Per u T) (pv:Per v T) (pw:Per w T)
  (s:ℝ):(∫ t in s..(s+T),u t)=h*T*a:=by
 let F:=λ t↦v t+a*w t+(a*h)*(t-Real.log (u t))
 have diff (t:ℝ):HD F (u t) t:=by
  have dlog:HD (λ t↦Real.log (u t)) (1-w t) t:=by
   apply((du t).log (hu t).ne').congr_deriv
   exact mulDivR _ (hu t).ne'
  apply(((dv t).add ((dw t).const_mul a)).add
   (((dId t).sub dlog).const_mul (a*h))).congr_deriv
  ring
 have cu:=contIff.mpr λ t↦(du t).continuousAt
 rw[intFTC (λ t _↦diff t)
  (cu.intervalIntegrable _ _)]
 unfold F
 rw[pu s,pv s,pw s]
 ring
private lemma no_crest {u v:Fn}{m l T:ℝ}
  (hm:0<m) (hu:∀t,0<u t) (pv:Per v T)
  (du:∀t,HD u (v (t/m)/m*u t) t)
  (rise:∀t∈Ioo l 0,0<v t) (fall:∀t∈Ioo 0 (l+T),v t<0)
  (t:ℝ) (ht:t∈Ioo 0 (m*T)):¬ LMax u t:=by
 intro top
 rcases lt_or_ge (t/m) (l+T) with lt|ge
 ·have neg:=fall (t/m) ⟨divP ht.1 hm,lt⟩
  exact(mul_neg_of_neg_of_pos (divNeg neg hm) (hu t)).ne
   (top.hasDerivAt_eq_zero (du t))
 have mono:SMOn u (Icc t (m*T)):=by
  have cu:=contIff.mpr λ t↦(du t).continuousAt
  apply strictOnD (cvxIcc _ _) cu.continuousOn
  intro y hy
  rw[intIcc] at hy
  rw[(du y).deriv]
  have low:=lt_of_le_of_lt ge (div_lt_div_of_pos_right hy.1 hm)
  have high:y/m<T:=(divLt hm).mpr (by rw[mulC]; exact hy.2)
  have h:=rise (y/m-T) ⟨by linarith only[low],subN.mpr high⟩
  rw[pv.sub_eq] at h
  exact mulP (divP h hm) (hu y)
 have maxev:∀ᶠ y in 𝓝[>] t,u y≤u t:=Eventually.filter_mono nhdsWithin_le_nhds top
 obtain⟨y,le,hy⟩:=(maxev.and (evMem.mpr (Ioo_mem_nhdsGT ht.2))).exists
 exact(mono (leftIcc.mpr ht.2.le) (ooInCc hy) hy.1).not_ge le
lemma fast {m b T:ℝ}{X v a:Fn}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a) (hT:0<T)
  (per:∀t,X (t+T)=X t∧v (t+T)=v t∧a (t+T)=a t)
  (least:∀s:ℝ,0<s→
   (∀t,X (t+s)=X t∧v (t+s)=v t∧a (t+s)=a t)→T≤s)
  (high:∀t,X t≤X 0):
  ∃v' w':Fn,FC ((1-b)/m) (b/m) (m*T) (λ t↦b*(1-b)*X (t/m)/m^3) v' w':=by
 have pm:0<m:=zeroLt.trans hm
 have pp:=mulP hb (subP.mpr hb')
 obtain⟨l,hl,ht,vl,vz,rise,fall⟩:=Cone.two_at hm hb hb' c hT per least high
 let u:=λ t↦b*(1-b)*X (t/m)/m^3
 let V:=λ t↦(b*(m-v (t/m))-a (t/m))/m^2
 let w:=λ t↦(m-v (t/m))/m
 have pos (t:ℝ):0<u t∧0<V t∧0<w t:=
  ⟨divP (mulP pp (c.1 _).1) (powP pm 3),
   divP (subP.mpr (c.1 _).2.2) (powP pm 2),
   divP (subP.mpr (c.1 _).2.1) pm⟩
 have du' (t:ℝ):HD u (v (t/m)/m*u t) t:=by
  have dx:=(c.2.1 (t/m)).1.comp t ((dId t).div_const m)
  apply((dx.const_mul (b*(1-b))).div_const (m^3)).congr_deriv
  unfold u
  ring
 have du (t:ℝ):HD u ((1-w t)*u t) t:=by
  apply(du' t).congr_deriv
  have h:v (t/m)/m=1-w t:=by unfold w; field_simp; ring
  rw[h]
 have dv (t:ℝ):HD V (u t-(1-b)/m*V t) t:=by
  obtain⟨_,dy,da⟩:=c.2.1 (t/m)
  have dt:=(dId t).div_const m
  apply(((((dy.comp t dt).const_sub m).const_mul b).sub (da.comp t dt)).div_const
   (m^2)).congr_deriv
  dsimp only[u,V,Function.comp_apply]
  ring
 have dw (t:ℝ):HD w (V t-b/m*w t) t:=by
  have dy:=(c.2.1 (t/m)).2.1.comp t ((dId t).div_const m)
  apply((dy.const_sub m).div_const m).congr_deriv
  dsimp only[V,w,Function.comp_apply]
  ring
 have pu:Per u (m*T):=by
  intro t
  unfold u
  rw[add_div,mulDivL _ pm.ne',(per _).1]
 have pv:Per V (m*T):=by
  intro t
  unfold V
  rw[add_div,mulDivL _ pm.ne',(per _).2.1,(per _).2.2]
 have pw:Per w (m*T):=by
  intro t
  unfold w
  rw[add_div,mulDivL _ pm.ne',(per _).2.1]
 refine⟨V,w,pos,du,dv,dw,pu,pv,pw,mulP pm hT,?_,?_,?_,?_,?_⟩
 ·intro t
  rw[zeroDiv]
  exact divLeR (mulLeL (high _) pp.le) (powP pm 3).le
 ·unfold w
  rw[zeroDiv,vz,subZ,div_self pm.ne']
 ·exact no_crest pm (λ t↦(pos t).1) (λ t↦(per t).2.1) du' rise fall
 ·exact all_area (λ t↦(pos t).1) du dv dw pu pv pw
 ·refine⟨m*l,mulPN pm hl,?_,?_,?_,?_⟩
  ·rw[←mul_add]
   exact mulP pm ht
  ·unfold w
   rw[mulDivL _ pm.ne',vl,subZ,div_self pm.ne']
  ·intro t h
   have low:l<t/m:=(ltDiv pm).mpr (by rw[mulC]; exact h.1)
   have hpos:=rise _ ⟨low,divNeg h.2 pm⟩
   unfold w
   rw[divLt pm,oneM]
   exact sub_lt_self _ hpos
  ·intro t h
   have high':t/m<l+T:=(divLt pm).mpr (by rw[mulC,mul_add]; exact h.2)
   have hneg:=fall _ ⟨divP h.1 pm,high'⟩
   unfold w
   rw[ltDiv pm,oneM]
   linarith only[hneg]
open Phase
private lemma shifted {f:Fn}{x d t:ℝ}(hf:HD f x (t+d)):
  HD (move d f) x t:=by
 apply(hf.comp t ((dId t).add_const d)).congr_deriv
 exact mul_one _
def Minors.translate {b T:ℝ}{X:Fn}{ρ:ℝ}(z:Minors b T ρ X) (d:ℝ):
  Minors b T ρ (move d X) where
 x:=move d z.x
 n:=move d z.n
 r:=move d z.r
 pos:=λ t↦z.pos (t+d)
 eqs:=λ t↦⟨shifted (z.eqs (t+d)).1,shifted (z.eqs (t+d)).2.1,
  shifted (z.eqs (t+d)).2.2⟩
 per:=by
  intro t
  unfold move
  rw[addRC]
  exact z.per (t+d)
lemma Minors.fast {m b T:ℝ}{X v a:Fn}{ρ:ℝ}(z:Minors b T ρ X)
  (hm:1<m) (hb:0<b) (hb':b<1)
  (c:SC m b b 1 (1-b) X v a) (hT:0<T)
  (per:∀t,X (t+T)=X t∧v (t+T)=v t∧a (t+T)=a t)
  (least:∀s:ℝ,0<s→
   (∀t,X (t+s)=X t∧v (t+s)=v t∧a (t+s)=a t)→T≤s):
  ∃X' v' w':Fn,Nonempty (Minors b T ρ X')∧
   FC ((1-b)/m) (b/m) (m*T) (λ t↦b*(1-b)*X' (t/m)/m^3) v' w'∧
   ∀t,0<X' t:=by
 have px:Per X T:=λ t↦(per t).1
 obtain⟨_,d,_,_,he⟩:=extrema (v:=λ t↦v t*X t) px hT (λ t↦(c.2.1 t).1)
 have high (t:ℝ):move d X t≤move d X 0:=by
  unfold move
  rw[zeroAdd]
  exact(he (t+d)).2
 have pp (t:ℝ):move d X (t+T)=move d X t∧move d v (t+T)=move d v t∧
   move d a (t+T)=move d a t:=by
  unfold move
  rw[addRC]
  exact per (t+d)
 have cc:SC m b b 1 (1-b) (move d X) (move d v) (move d a):=by
  refine⟨λ t↦c.1 (t+d),?_,⟨T,hT,pp⟩,?_⟩
  ·intro t
   exact⟨shifted (c.2.1 (t+d)).1,shifted (c.2.1 (t+d)).2.1,shifted (c.2.1 (t+d)).2.2⟩
  obtain⟨s,t,h⟩:=c.2.2.2
  exact⟨s-d,t-d,by simpa only[move,subAdd] using h⟩
 have ll:∀s:ℝ,0<s→
   (∀t,move d X (t+s)=move d X t∧move d v (t+s)=move d v t∧
    move d a (t+s)=move d a t)→T≤s:=by
  intro s hs ps
  apply least s hs
  intro t
  have h:=ps (t-d)
  unfold move at h
  rwa[addRC (t-d) s d,subAdd] at h
 obtain⟨V,w,cycle⟩:=HG.fast hm hb hb' cc hT pp ll high
 exact⟨move d X,V,w,⟨z.translate d⟩,cycle,λ t↦(cc.1 t).1⟩
end HG
end
section
namespace HG.FC
open Set Function Filter MeasureTheory
lemma portion {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) {s r:ℝ}(hs:s≤r) (hr:r≤s+T):
  (∫ t in s..r,u t)≤h*T*a:=by
 have cu:Cts u:=contIff.mpr λ t↦(z.du t).continuousAt
 rw[←z.area s]
 exact intervalIntegral.integral_mono_interval leR hs hr
  (Eventually.of_forall λ t↦(z.pos t).1.le) (cu.intervalIntegrable _ _)
lemma total {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (hh:0<h) (hha:h≤a) (low:∃t,w t≤5/100)
  (after:∀t∈Icc (0:ℝ) 3,1≤w t)
  (post:111/100<v 0-h+∫ t in (0:ℝ)..3,u t):
  111/100+95/100*(h+a)≤h*T*a:=by
 have ha:=hh.trans_le hha
 have cu:Cts u:=contIff.mpr λ t↦(z.du t).continuousAt
 have cw:Cts w:=contIff.mpr λ t↦(z.dw t).continuousAt
 obtain⟨x,_,_,_,lev⟩:=Phase.extrema z.pw z.posT z.dw
 obtain⟨s,hs,e⟩:=z.pw.exists_mem_Ioc z.posT x (3-T)
 have minw:LMin w s:=Eventually.of_forall λ t↦e.symm.trans_le (lev t).1
 have zero:v s-h*w s=0:=minw.hasDerivAt_eq_zero (z.dw s)
 obtain⟨t,ht⟩:=low
 have small:w s≤5/100:=e.symm.trans_le ((lev t).1.trans ht)
 have left:s≤0:=by
  by_contra! h
  linarith only[small,after s ⟨h.le,by linarith only[hs.2]⟩]
 have big:=z.portion (s:=s) (r:=3) (by linarith only[left]) (by linarith only[hs.1])
 rw[←intAdj (cu.intervalIntegrable s 0)
  (cu.intervalIntegrable 0 3)] at big
 let f:=λ t↦u t-a*h*w t
 have cf:Cts f:=cu.sub (cConst.mul cw)
 have der (t:ℝ):HD (λ t↦v t+a*w t) (f t) t:=by
  apply((z.dv t).add ((z.dw t).const_mul a)).congr_deriv
  unfold f
  ring
 have bound:=intMono (μ:=volume) left (cf.intervalIntegrable s 0)
  (cu.intervalIntegrable s 0) λ t _↦
   subLe _ (mulNN (mulP ha hh).le (z.pos t).2.2.le)
 rw[intFTC (λ t _↦der t)
  (cf.intervalIntegrable _ _),z.w0] at bound
 linarith only[post,big,bound,zero,mulLeL small (add_pos ha hh).le]
end HG.FC
end
section
namespace High
open Real Set Function
lemma filter_bound {x y f:ℝ→ℝ}{T b:ℝ}(hT:0<T) (hb:0<b)
  (px:Per x T) (py:Per y T)
  (dx:∀t,HD x (f t) t) (dy:∀t,HD y (x t-b*y t) t)
  (hf:∀t,f t≤x t) (t:ℝ):x t≤(1+b)*y t:=by
 let F:=λ s↦x s-(1+b)*y s
 have dF (s:ℝ):HD F (f s-(1+b)*(x s-b*y s)) s:=
  (dx s).sub ((dy s).const_mul (1+b))
 have cF:Cts F:=contIff.mpr λ s↦(dF s).continuousAt
 have pF:Per F T:=λ s↦by simp only[F,px s,py s]
 obtain⟨s,_,hm⟩:=ccIcc.exists_isMaxOn
  (nonempty_Icc.mpr (leAddR hT.le:(0:ℝ)≤0+T)) cF.continuousOn
 have ma (u:ℝ):F u≤F s:=by
  have h:F u∈F '' Icc 0 (0+T):=by
   rw[pF.image_Icc hT]
   exact inRng u
  obtain⟨r,hr,eq⟩:=h
  exact eq▸maxIff.mp hm r hr
 have loc:LMax F s:=Filter.Eventually.of_forall ma
 have h0:b*F s≤b*0:=by
  dsimp only[F]
  linarith only[loc.hasDerivAt_eq_zero (dF s),hf s]
 exact sub_nonpos.mp ((ma t).trans (le_of_mul_le_mul_left h0 hb))
private lemma increasing {F f:ℝ→ℝ}{σ:ℝ}(hs:σ≤0)
  (dF:∀s,HD F (f s) s)
  (hf:∀s∈Icc σ 0,0≤f s):F σ≤F 0:=by
 have hm:MonotoneOn F (Icc σ 0):=by
  apply monoOnD (cvxIcc σ 0)
   (λ s _↦(dF s).continuousAt.continuousWithinAt)
   (λ s _↦(dF s).hasDerivWithinAt)
  exact λ s hx↦hf s (intSub hx)
 exact hm ⟨leR,hs⟩ ⟨hs,leR⟩ hs
private lemma times {w r:ℝ→ℝ}{σ:ℝ}
  (dw:∀t,HD w (r t) t) (hs:σ≤0) (h0:w 0=1) (hσ:w σ=1/10)
  (lo:∀t∈Icc σ 0,68/100*(w t-5/100)≤r t) (hi:∀t,r t≤w t):
  σ≤-2∧-(44/10)≤σ:=by
 constructor
 ·have dF (t:ℝ):HD (λ s↦-(w s*exp (-s)))
    ((w t-r t)*exp (-t)) t:=by
   apply((dw t).mul ((dId t).neg.exp)).neg.congr_deriv
   simp only[Pi.neg_apply]
   ring
  have h:=increasing hs dF λ t _↦
   mulNN (subNN.mpr (hi t)) (expP _).le
  simp only[h0,hσ,neg_zero,expZ] at h
  have he:exp 2≤10:=by
   rw[show(2:ℝ)=1+1 by norm_num,expAdd]
   have h1:exp 1≤3:=by linarith only[eUpper]
   exact(mulLe h1 h1 (expP _).le (by norm_num)).trans (by norm_num)
  have hb:2≤-σ:=expLe.mp (he.trans (by linarith only[h]))
  linarith only[hb]
 ·have dF (t:ℝ):HD (λ s↦(w s-5/100)*exp (-(68/100)*s))
    ((r t-68/100*(w t-5/100))*exp (-(68/100)*t)) t:=by
   apply(((dw t).sub_const (5/100)).mul
    (((dId t).const_mul (-(68/100))).exp)).congr_deriv
   ring
  have h:=increasing hs dF λ t ht↦
   mulNN (subNN.mpr (lo t ht)) (expP _).le
  simp only[h0,hσ,mulZ,expZ] at h
  have he:19≤exp (68/100*(44/10)):=by
   refine leT ?_ (sumExp (by norm_num) 8)
   simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
   norm_num
  have hb:-(68/100)*σ≤68/100*(44/10):=
   expLe.mp ((show exp (-(68/100)*σ)≤19 by linarith only[h]).trans he)
  linarith only[hb]
private lemma crest {u w r:ℝ→ℝ}{σ α h:ℝ}
  (hh:0<h) (ha:h≤α) (hal:α≤1/11)
  (du:∀t,HD u ((1-w t)*u t) t)
  (dw:∀t,HD w (r t) t)
  (dr:∀t,HD r (u t-(α+h)*r t-α*h*w t) t)
  (hs:σ≤0) (h0:w 0=1) (hσ:w σ=1/10)
  (hr:∀t∈Icc σ 0,w t∈Icc (1/10) 1∧68/100*(w t-5/100)≤r t)
  (hi:∀t,r t≤w t) (he:u σ-9/10*r σ≤3/100):u 0≤65/100:=by
 let F:=λ t↦r t*(1-w t)+w t^2/2+1/4*(w t-w t^2/2)-u t
 let f:=λ t↦r t*(w t-r t)+(1-w t)*((1/4-α-h)*r t-α*h*w t)
 have dF (t:ℝ):HD F (f t) t:=by
  have dp:=((dw t).pow 2).div_const 2
  apply(((((dr t).mul ((dw t).const_sub 1)).add dp).add
   (((dw t).sub dp).const_mul (1/4))).sub (du t)).congr_deriv
  dsimp only[f]
  ring
 have hf (t:ℝ) (ht:t∈Icc σ 0):0≤f t:=by
  obtain⟨⟨hl,hu⟩,hj⟩:=hr t ht
  have pw:0≤w t:=by linarith only[hl]
  have pr:0≤r t:=by linarith only[hl,hj]
  have hj':34/100*w t≤r t:=by linarith only[hl,hj]
  have hm:α*h≤(1/11:ℝ)*(1/11):=
   mulLe hal (ha.trans hal) hh.le (by norm_num)
  refine addNN (mulNN pr (subNN.mpr (hi t)))
   (mulNN (subNN.mpr hu) (subNN.mpr ?_))
  linarith only[hj',pw,mulLeR hm pw,
   mulLeR hal pr,mulLeR (ha.trans hal) pr]
 have hf':=increasing hs dF hf
 dsimp only[F] at hf'
 rw[h0,hσ] at hf'
 linarith only[hf',he]
lemma height {u v w:ℝ→ℝ}{σ α h T:ℝ}(hh:0<h) (ha:h≤α)
  (hal:α≤1/11) (hT:0<T)
  (pu:Per u T) (pv:Per v T) (pw:Per w T)
  (hu:∀t,0<u t) (hw:∀t,0<w t)
  (du:∀t,HD u ((1-w t)*u t) t)
  (dv:∀t,HD v (u t-α*v t) t)
  (dw:∀t,HD w (v t-h*w t) t)
  (hs:σ≤0) (h0:w 0=1) (hσ:w σ=1/10)
  (hr:∀t∈Icc σ 0,w t∈Icc (1/10) 1∧68/100*(w t-5/100)≤v t-h*w t):
  u 0≤65/100∧u σ≤12/100∧σ≤-2∧-(44/10)≤σ:=by
 have uv:∀t,u t≤(1+α)*v t:=
  filter_bound hT (hh.trans_le ha) pu pv du dv
   (λ t↦by linarith only[mulP (hw t) (hu t)])
 have vw:∀t,v t≤(1+h)*w t:=
  filter_bound hT hh pv pw dv dw (λ t↦by linarith only[uv t])
 let r:=λ t↦v t-h*w t
 have hi (t:ℝ):r t≤w t:=by
  dsimp only[r]
  linarith only[vw t]
 have dr (t:ℝ):HD r (u t-(α+h)*r t-α*h*w t) t:=by
  apply((dv t).sub ((dw t).const_mul h)).congr_deriv
  dsimp only[r]
  ring
 have vb:v σ≤(1+1/11)*(1/10):=by
  have h':=vw σ
  rw[hσ] at h'
  linarith only[h',ha,hal]
 have av:α*v σ≤1/11*((1+1/11)*(1/10)):=
  (mulLeL vb (hh.trans_le ha).le).trans
   (mulLeR hal (by norm_num))
 have he:u σ-9/10*r σ≤3/100:=by
  dsimp only[r]
  rw[hσ]
  linarith only[av,vb,uv σ,ha,hal]
 exact⟨crest hh ha hal du dw dr hs h0 hσ hr hi he,by linarith only[av,vb,uv σ],
  times dw hs h0 hσ (λ t ht↦(hr t ht).2) hi⟩
end High
end
section
namespace High
open Set MeasureTheory Real
private lemma tanV {a E:ℝ}(hE:0≤E) (he:E≤exp (-a)) (x:ℝ):
  E*(1+a-x)≤exp (-x):=by
 rcases le_total (1+a-x) 0 with h | h
 ·exact(mulNP' hE h).trans (expNN _)
 have h':1+a-x≤exp (a-x):=by linarith only[oneExp (a-x)]
 refine(mulLe he h' h (expNN _)).trans_eq ?_
 rw[←expAdd,show-a+(a-x)=-x by ring]
private lemma first:882/1000≤exp (-(99/800)):=by
 have h:24/10≤exp (701/800):=by
  refine leT ?_ (sumExp (by norm_num) 6)
  simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
  norm_num
 rw[show-(99/800:ℝ)=701/800-1 by norm_num,exp_sub,leDiv (expP _)]
 linarith only[h,eUpper]
private lemma second:373/1000≤exp (-(2359/2400)):=by
 rw[show-(2359/2400:ℝ)=41/2400-1 by norm_num,exp_sub,leDiv (expP _)]
 linarith only[oneExp (41/2400),eUpper]
private lemma third:48/1000≤exp (-(7253/2400)):=by
 rw[show-(7253/2400:ℝ)=-(53/2400)-(3:ℕ)*(1:ℝ) by norm_num,exp_sub,expNat,
  leDiv (by positivity)]
 have he:=powLeL (expNN 1) eUpper.le 3
 linarith only[oneExp (-(53/2400)),he]
def post_prim (r C E a t:ℝ):=C*(E*((1+a)*t-r*t^3/6-C*t^4/24))
lemma post_piece {u:ℝ→ℝ}{r C a E s:ℝ}
  (hu:Cts u) (hc:0≤C) (hs:0≤s) (hs':s+1≤3)
  (hE:0≤E) (he:E≤exp (-a))
  (low:∀t∈Icc (0:ℝ) 3,C*exp (-(r*t^2/2+C*t^3/6))≤u t):
  post_prim r C E a (s+1)-post_prim r C E a s≤∫ t in s..s+1,u t:=by
 let f:=λ t:ℝ↦C*(E*(1+a-(r*t^2/2+C*t^3/6)))
 have cf:Cts f:=by unfold f; fun_prop
 have der (t:ℝ):HD (post_prim r C E a) (f t) t:=by
  have d:=dId t
  apply(((((d.const_mul (1+a)).sub (((d.pow 3).const_mul r).div_const 6)).sub
   (((d.pow 4).const_mul C).div_const 24)).const_mul E).const_mul C).congr_deriv
  unfold f
  ring
 rw[←intFTC (λ t _↦der t)
   (cf.intervalIntegrable s (s+1))]
 apply intMono (by linarith only) (cf.intervalIntegrable s (s+1))
  (hu.intervalIntegrable s (s+1))
 intro t ht
 exact(mulLeL (tanV hE he _) hc).trans
  (low t ⟨hs.trans ht.1,ht.2.trans hs'⟩)
lemma post_mass {u:ℝ→ℝ}{r C:ℝ}
  (hu:Cts u) (hr:655/1000≤r)
  (hc:35/100≤C) (hc':C≤65/100)
  (low:∀t∈Icc (0:ℝ) 3,C*exp (-(r*t^2/2+C*t^3/6))≤u t):
  111/100< r+∫ t in (0:ℝ)..3,u t:=by
 have hc0:0≤C:=by linarith only[hc]
 have p0:=post_piece (s:=0) hu hc0 (by norm_num) (by norm_num) (by norm_num) first low
 have p1:=post_piece (s:=1) hu hc0 (by norm_num) (by norm_num) (by norm_num) second low
 have p2:=post_piece (s:=2) hu hc0 (by norm_num) (by norm_num) (by norm_num) third low
 rw[zeroAdd] at p0
 rw[show(1:ℝ)+1=2 by norm_num] at p1
 rw[show(2:ℝ)+1=3 by norm_num] at p2
 rw[←intAdj
  (hu.intervalIntegrable 0 2) (hu.intervalIntegrable 2 3),
  ←intAdj
  (hu.intervalIntegrable 0 1) (hu.intervalIntegrable 1 2)]
 unfold post_prim at p0 p1 p2
 linarith only[p0,p1,p2,hr,hc,
  mulNN (subNN.mpr hr) (subNN.mpr hc'),
  mulNN (subNN.mpr hc) (subNN.mpr hc')]
private lemma from_zero {f g:ℝ→ℝ}
  (der:∀t,HD f (g t) t)
  (slope:∀t∈Icc (0:ℝ) 3,0≤g t) (t:ℝ) (ht:t∈Icc (0:ℝ) 3):
  f 0≤f t:=by
 have mono:MonotoneOn f (Icc (0:ℝ) 3):=
  monoOnD (cvxIcc _ _)
   (λ x _↦(der x).continuousAt.continuousWithinAt)
   (λ x _↦(der x).hasDerivWithinAt)
   (λ x hx↦slope x (intSub hx))
 exact mono ⟨leR,by norm_num⟩ ht ht.1
lemma post_lower {a h T:ℝ}{u v w:Fn}(z:HG.FC a h T u v w)
  (hh:0<h) (hha:h≤a)
  (after:∀t∈Set.Icc (0:ℝ) 3,1≤w t):
  ∀t∈Icc (0:ℝ) 3,u 0*exp (-((v 0-h)*t^2/2+u 0*t^3/6))≤u t:=by
 let r:=v 0-h
 let C:=u 0
 have ha:0<a:=hh.trans_le hha
 have dv (t:ℝ):HD (λ t↦C*t-v t) (C-(u t-a*v t)) t:=by
  apply(((dId t).const_mul C).sub (z.dv t)).congr_deriv
  ring
 have dv0 (t:ℝ) (_:t∈Icc (0:ℝ) 3):0≤C-(u t-a*v t):=
  subNN.mpr ((subLe _ (mulP ha (z.pos t).2.1).le).trans (z.crest _))
 have dw (t:ℝ):HD (λ t↦r*t+C*t^2/2-w t)
   (r+C*t-(v t-h*w t)) t:=by
  have dt:=dId t
  apply(((dt.const_mul r).add (((dt.pow 2).const_mul C).div_const 2)).sub
   (z.dw t)).congr_deriv
  ring
 have dw0 (t:ℝ) (ht:t∈Icc (0:ℝ) 3):0≤r+C*t-(v t-h*w t):=by
  unfold r
  linarith only[from_zero dv dv0 t ht,mulLeL (after t ht) hh.le]
 let F:=λ t:ℝ↦r*t^2/2+C*t^3/6
 have dF (t:ℝ):HD F (r*t+C*t^2/2) t:=by
  have dt:=dId t
  apply((((dt.pow 2).const_mul r).div_const 2).add
   (((dt.pow 3).const_mul C).div_const 6)).congr_deriv
  ring
 have de (t:ℝ):HD (λ t↦u t*exp (F t))
   ((1+r*t+C*t^2/2-w t)*u t*exp (F t)) t:=by
  apply((z.du t).mul (dF t).exp).congr_deriv
  ring
 have de0 (t:ℝ) (ht:t∈Icc (0:ℝ) 3):
   0≤(1+r*t+C*t^2/2-w t)*u t*exp (F t):=by
  refine mulNN (mulNN ?_ (z.pos t).1.le) (expNN _)
  linarith only[from_zero dw dw0 t ht,z.w0]
 intro t ht
 have low:=from_zero de de0 t ht
 have hz:F 0=0:=by simp[F]
 rw[hz,expZ,mul_one] at low
 rw[exp_neg,←div_eq_mul_inv,divLe (expP _)]
 exact low
lemma post {a h T:ℝ}{u v w:Fn}(z:HG.FC a h T u v w)
  (hh:0<h) (hha:h≤a) (hr:655/1000≤v 0-h)
  (hc:35/100≤u 0) (hc':u 0≤65/100)
  (after:∀t∈Set.Icc (0:ℝ) 3,1≤w t):
  111/100<v 0-h+∫ t in (0:ℝ)..3,u t:=by
 have cu:Cts u:=contIff.mpr λ t↦(z.du t).continuousAt
 exact post_mass cu hr hc hc' (post_lower z hh hha after)
end High
end
section
namespace HG
open Function Set MeasureTheory
structure Ascent (h:ℝ) (u v w:Fn):Prop where
 low:∃t,w t≤5/100
 height:35/100≤u 0
 speed:655/1000≤v 0-h
 crossing:∃σ:ℝ,σ≤0∧w σ=1/10∧
  ∀t∈Icc σ 0,w t∈Icc (1/10) 1∧68/100*(w t-5/100)≤v t-h*w t
lemma FC.estimates {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w)
  (hh:0<h) (ha:h≤a) (hal:a≤1/11) (rise:Ascent h u v w):
  111/100+95/100*(h+a)≤h*T*a∧
  ∃s r:ℝ,s≤r∧r≤s+T∧High.MData u s r∧
   ∀t∈Icc r (s+T),u t≤h^3/100:=by
 obtain⟨σ,hs,hσ,hr⟩:=rise.crossing
 have hu:=λ t↦(z.pos t).1
 have hw:=λ t↦(z.pos t).2.2
 have hv:=λ t↦(z.pos t).2.1.le
 have eqs:=λ t↦And.intro (z.du t) (And.intro (z.dv t) (z.dw t))
 have pos:=λ t↦And.intro (hu t).le (And.intro (hv t) (hw t).le)
 obtain⟨uc,_,hs2,hs4⟩:=High.height hh ha hal z.posT z.pu z.pv z.pw hu hw
  z.du z.dv z.dw hs z.w0 hσ hr
 have vc:655/1000≤v 0:=by linarith only[rise.speed,hh]
 have post:=High.post z hh ha rise.speed rise.height uc (after hh ha hal eqs pos vc z.w0)
 have total:=z.total hh ha rise.low (after hh ha hal eqs pos vc z.w0) post
 let s:=σ-(13/10)/h
 let r:=(11/10)/h
 have s2:s≤-2-(13/10)/h:=by unfold s; linarith only[hs2]
 have start:s≤-(3/2):=by linarith only[s2,show 0<(13/10)/h by positivity]
 have finish:4≤r:=(leDiv hh).mpr (by linarith only[ha,hal])
 have ht:12<h*T:=by
  have h:=mulLeL hal (mulP hh z.posT).le
  linarith only[h,total,hh,ha]
 have hrs:r≤s+T:=by
  change(11/10)/h≤σ-(13/10)/h+T
  rw[sub_add_eq_add_sub,le_sub_iff_add_le,←add_div,divLe hh]
  linarith only[ht,mulLeR hs4 hh.le,ha,hal]
 obtain⟨center,late⟩:=pulse_decay hh ha hal (show r=(11/10)/h from rfl) eqs pos uc vc z.w0
 have d:High.MData u s r:=
  ⟨contIff.mpr λ t↦(z.du t).continuousAt,start,finish,
   High.before hh hs leR hu hv z.du z.dw uc z.w0 hσ hr,center,late⟩
 exact⟨total,s,r,by linarith only[start,finish],hrs,d,
  d.tail hh (ha.trans hal) s2 leR (z.pu s) z.single⟩
lemma Minors.stable {T:ℝ}{v w:Fn}{b m ρ:ℝ}{X:Fn}
  (f:Minors b T ρ X) (hb:0<b) (hb':b≤1/2)
  (hm:11*(1-b)≤m) (hx:∀t,0<X t)
  (z:FC ((1-b)/m) (b/m) (m*T) (λ t↦b*(1-b)*X (t/m)/m^3) v w)
  (rise:Ascent (b/m) (λ t↦b*(1-b)*X (t/m)/m^3) v w):ρ<1:=by
 have ho:b≤1-b:=by linarith only[hb']
 have hc:=hb.trans_le ho
 have hm0:0<m:=by linarith only[hc,hm]
 have hh:=divP hb hm0
 have ha:=divLeR ho hm0.le
 have hal:(1-b)/m≤1/11:=(divLe hm0).mpr (by linarith only[hm])
 obtain⟨lower,s,r,hs,hr,d,tail⟩:=z.estimates hh ha hal rise
 obtain⟨l,n,p,pos,eqs,init,back⟩:=f.shift hm0 hb ho hx s
 have aux:(1+b/(1-b))/(m/(1-b))=b/m+(1-b)/m:=by
  field_simp
  ring
 let data:PData (m/(1-b)) (b/(1-b)) ρ:={
  A:=b/m*(m*T)*((1-b)/m)
  a:=(1-b)/m
  h:=b/m
  d:=(1-b)/m-9/10*(b/m)
  s:=s
  r:=r
  T:=m*T
  u:=λ t↦b*(1-b)*X (t/m)/m^3
  l:=l
  n:=n
  p:=p
  ha:=by rw[one_div,inv_div]
  hh:=by field_simp
  hd:=rfl
  time:=by field_simp
  hsr:=hs
  hrs:=hr
  hu:=d.cont
  pos:=pos
  eqs:=eqs
  init:=init
  back:=back
  lower:=by rw[mulDivA (95/100:ℝ),aux]; exact lower
  area:=z.portion hs hr
  wm:=d.minus.le
  wp:=d.plus.le
  tail:=tail}
 exact data.stable ((leDiv hc).mpr hm) (divP hb hc)
  ((divLe hc).mpr (by linarith only[hb']))
end HG
end
section
namespace HG.FC
open Set Real Function Filter
private lemma filter_rate {x y f:Fn}{T k K:ℝ}(hT:0<T) (hk:0<k)
  (px:Per x T) (py:Per y T)
  (dx:∀t,HD x (f t) t) (dy:∀t,HD y (x t-k*y t) t)
  (hf:∀t,f t≤K*x t) (t:ℝ):x t-k*y t≤K*y t:=by
 let F:=λ s↦x s-(K+k)*y s
 let D:=λ s↦f s-(K+k)*(x s-k*y s)
 have dF (s:ℝ):HD F (D s) s:=(dx s).sub ((dy s).const_mul _)
 have pF:Per F T:=λ s↦by simp only[F,px s,py s]
 obtain⟨_,s,_,zero,top⟩:=Phase.extrema pF hT dF
 have neg:k*F s≤k*0:=by
  unfold D at zero
  unfold F
  linarith only[zero,hf s]
 have le:=(top t).2.trans (le_of_mul_le_mul_left neg hk)
 unfold F at le
 linarith only[le]
private def slope (h:ℝ) (v w:Fn) (t:ℝ):ℝ:=v t/w t-h
private def ratio (u w:Fn) (t:ℝ):ℝ:=u t/w t
private def primitive (a h:ℝ) (u v w:Fn) (t:ℝ):=
 ratio u w t-slope h v w t+(slope h v w t)^2/2-
  (a+h-a*h)*log (w t)+v t+a*w t-a*h*log (u t)
private lemma primitive_deriv {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (t:ℝ):
  HD (primitive a h u v w) ((1-a-h-slope h v w t)*(slope h v w t)^2) t:=by
 have pw:=(z.pos t).2.2
 have dL:HD (slope h v w)
   (ratio u w t-(a+slope h v w t)*(h+slope h v w t)) t:=by
  apply(((z.dv t).div (z.dw t) pw.ne').sub_const h).congr_deriv
  unfold ratio slope
  field_simp
  ring
 have dH:HD (ratio u w) ((1-slope h v w t)*ratio u w t-u t) t:=by
  apply((z.du t).div (z.dw t) pw.ne').congr_deriv
  unfold ratio slope
  field_simp
  ring
 have dlw:HD (λ s↦log (w s)) (slope h v w t) t:=by
  apply((z.dw t).log pw.ne').congr_deriv
  unfold slope
  field_simp
 have dlu:HD (λ s↦log (u s)) (1-w t) t:=by
  apply((z.du t).log (z.pos t).1.ne').congr_deriv
  exact mulDivR _ (z.pos t).1.ne'
 have e:=((dH.sub dL).add ((dL.pow 2).div_const 2)).sub (dlw.const_mul (a+h-a*h))
 apply(((e.add (z.dv t)).add ((z.dw t).const_mul a)).sub (dlu.const_mul (a*h))).congr_deriv
 ring
lemma rate_low {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (hh:0<h) (ha:h≤a) (sum:a+h≤1):
  ∃t,w t<a+h:=by
 by_contra! low
 have ku (t:ℝ):(1-w t)*u t≤(1-a-h)*u t:=
  mulLeR (by linarith only[low t]) (z.pos t).1.le
 have kv:=filter_rate z.posT (hh.trans_le ha) z.pu z.pv z.du z.dv ku
 have kw:=filter_rate z.posT hh z.pv z.pw z.dv z.dw kv
 have upper (t:ℝ):slope h v w t≤1-a-h:=by
  unfold slope
  rw[sub_le_iff_le_add,divLe (z.pos t).2.2]
  linarith only[kw t]
 have inc:Monotone (primitive a h u v w):=
  monoD (f':=λ t↦(1-a-h-slope h v w t)*(slope h v w t)^2)
   z.primitive_deriv (λ t↦mulNN (subNN.mpr (upper t)) (sqNN _))
 have per:Per (primitive a h u v w) T:=by
  intro t
  simp only[primitive,ratio,slope,z.pu t,z.pv t,z.pw t]
 have nn (t:ℝ):0≤v t-h*w t:=by
  have mx:LMax (primitive a h u v w) t:=by
   apply Eventually.of_forall
   intro y
   obtain⟨x,hx,e⟩:=per.exists_mem_Ioc z.posT y t
   exact e.trans_le ((inc hx.2).trans_eq (per t))
  have eq:=mx.hasDerivAt_eq_zero (z.primitive_deriv t)
  by_contra! neg
  have sl:slope h v w t<0:=by
   unfold slope
   exact subN.mpr ((divLt (z.pos t).2.2).mpr (subN.mp neg))
  exact(mulP (by linarith only[sum,sl]:0<1-a-h-slope h v w t)
   (sqPos sl.ne)).ne' eq
 have mono:Monotone w:=monoD (f':=λ t↦v t-h*w t) z.dw nn
 obtain⟨l,hl,_,wl,left,_⟩:=z.swing
 obtain⟨x,hx⟩:=exists_between hl
 exact(left x hx).not_ge (wl.symm.trans_le (mono hx.1.le))
lemma initial_low {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (hh:0<h) (ha:h≤a) (hal:a≤1/11):
  ∃t,w t<2/11:=by
 obtain⟨t,ht⟩:=z.rate_low hh ha (by linarith only[ha,hal])
 exact⟨t,ht.trans_le (by linarith only[ha,hal])⟩
end HG.FC
end
section
namespace HG.FC
open Set Real Function Filter
private def weighted (k:ℝ) (f g:Fn) (t:ℝ):=exp (k*t)*(f t-k*g t)
private lemma dweight {k:ℝ}{f g F:Fn}
  (df:∀t,HD f (F t) t)
  (dg:∀t,HD g (f t-k*g t) t) (t:ℝ):
  HD (weighted k f g) (exp (k*t)*F t) t:=by
 apply((((dId t).const_mul k).exp).mul
  ((df t).sub ((dg t).const_mul k))).congr_deriv
 simp only[Pi.sub_apply]
 ring
private lemma mvt {x y:ℝ}{f g:Fn}(df:∀t,HD f (g t) t)
  (lt:x<y):∃c∈Ioo x y,g c=(f y-f x)/(y-x):=by
 have cf:=contIff.mpr λ t↦(df t).continuousAt
 exact exists_hasDerivAt_eq_slope f g lt cf.continuousOn λ t _↦df t
private lemma increase {x y:ℝ}{f g:Fn}(df:∀t,HD f (g t) t)
  (lt:x<y) (pos:∀t∈Ioo x y,0<g t):f x<f y:=by
 obtain⟨c,hc,eq⟩:=mvt df lt
 have h:=(pos c hc).trans_eq eq
 rw[ltDiv (subP.mpr lt),zero_mul] at h
 exact subP.mp h
private lemma bottom {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) {B:ℝ}(hb:B<1) (low:∃t,w t<B):
  ∃k l,k<l∧l<0∧w l<B∧w k=1∧v l-h*w l=0∧
   ∀t∈Ioo k 0,w t<1:=by
 obtain⟨k,hk,_,wk,left,right⟩:=z.swing
 obtain⟨t,ht⟩:=low
 obtain⟨x,hx,e⟩:=z.pw.exists_mem_Ioc z.posT t k
 have wx:w x<B:=e.symm.trans_lt ht
 have xn:x≤0:=by
  by_contra! he
  rcases hx.2.eq_or_lt with eq|lt
  ·rw[eq,z.pw k,wk] at wx
   exact hb.asymm wx
  ·linarith only[right x ⟨he,lt⟩,wx,hb]
 have cw:=contIff.mpr λ t↦(z.dw t).continuousAt
 obtain⟨l,hl,mn⟩:=ccIcc.exists_isMinOn
  (nonempty_Icc.mpr hk.le) cw.continuousOn
 have wl:=(mn (show x∈Icc k 0 from⟨hx.1.le,xn⟩)).trans_lt wx
 have kl:k<l:=hl.1.lt_of_ne (by
  intro eq
  rw[←eq,wk] at wl
  exact hb.asymm wl)
 have ln:l<0:=hl.2.lt_of_ne (by
  intro eq
  rw[eq,z.w0] at wl
  exact hb.asymm wl)
 exact⟨k,l,kl,ln,wl,wk,(mn.isLocalMin (Icc_mem_nhds kl ln)).hasDerivAt_eq_zero (z.dw l),left⟩
lemma rise_low {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (_hh:0<h) (_ha:h≤a) {B:ℝ}(hb:B<1) (low:∃t,w t<B):
  ∃l,l≤0∧w l<B∧v l-h*w l=0∧
   (∀t∈Ioo l 0,0<v t-h*w t)∧a*h*w l<u l:=by
 obtain⟨k,l,kl,ln,wl,wk,r0,left⟩:=z.bottom hb low
 obtain⟨s,hs,es⟩:=mvt z.dw kl
 have ns:v s-h*w s<0:=by
  rw[es]
  exact divNeg (by linarith only[wl,wk,hb]) (subP.mpr kl)
 have ws:weighted h v w s<0:=mulPN (expP _) ns
 have zl:weighted h v w l=0:=by rw[weighted,r0,mulZ]
 have dW:=dweight z.dv z.dw
 have dV:=dweight z.du z.dv
 obtain⟨q,hq,eq⟩:=mvt dW hs.2
 have qpos:0<u q-a*v q:=by
  exact posMulR (eq.trans_gt
   (divP (subP.mpr (ws.trans_eq zl.symm)) (subP.mpr hs.2))) (expP _).le
 have power (x:ℝ) (hx:x∈Ico l 0):0<u x-a*v x:=by
  have qq:=hq.2.trans_le hx.1
  have i:weighted a u v q<weighted a u v x:=by
   apply increase dV qq
   intro y hy
   exact mulP (expP _) (mulP (subP.mpr (left y
    ⟨hs.1.trans (hq.1.trans hy.1),hy.2.trans hx.2⟩)) (z.pos y).1)
  have positive:0<weighted a u v q:=mulP (expP _) qpos
  exact posMulR (positive.trans i) (expP _).le
 refine⟨l,ln.le,wl,r0,?_,?_⟩
 ·intro t ht
  have i:weighted h v w l<weighted h v w t:=by
   apply increase dW ht.1
   intro y hy
   exact mulP (expP _) (power y ⟨hy.1.le,hy.2.trans ht.2⟩)
  exact posMulR (zl.symm.trans_lt i) (expP _).le
 ·have p:=power l ⟨leR,ln⟩
  rw[subEq.mp r0] at p
  rw[mulA]
  exact subP.mp p
lemma rise {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (hh:0<h) (ha:h≤a) (low:∃t,w t<5/100):
  ∃l,l≤0∧w l<5/100∧v l-h*w l=0∧
   (∀t∈Ioo l 0,0<v t-h*w t)∧a*h*w l<u l:=
 z.rise_low hh ha (by norm_num:(5:ℝ)/100<1) low
lemma initial_rise {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (hh:0<h) (ha:h≤a) (low:∃t,w t<2/11):
  ∃l,l≤0∧w l<2/11∧v l-h*w l=0∧
   (∀t∈Ioo l 0,0<v t-h*w t)∧a*h*w l<u l:=
 z.rise_low hh ha (by norm_num:(2:ℝ)/11<1) low
end HG.FC
end
section
namespace HG.FC
open Real Set Filter Topology
private lemma initStep1 {e j r:ℝ}(he:0≤e) (he':e≤1/121)
  (hj:0≤j) (hj':j≤9/11)
  (hr:9/11*j-278/1000*j^2≤r):
  0≤r*(r-(9/11*j-278/1000*j^2))+e*(9/11-j)*(2/11+j-r/(9/11)):=by
 have hr0:0≤r:=by
  linarith only[hr,hj,mulLeR hj' hj]
 have hd:0≤e*(9/11-j):=mulNN he (subNN.mpr hj')
 by_cases h:0≤2/11+j-r/(9/11)
 ·exact addNN (mulNN hr0 (subNN.mpr hr)) (mulNN hd h)
 have high:e≤r-(9/11*j-278/1000*j^2):=by
  linarith only[h,he',sqNN j]
 linarith only[mulLeL high hr0,
  mulNN hd (show 0≤2/11+j by positivity),
  mulNN (mulNN he hj) hr0]
private lemma initStep2 {d e j r u:ℝ}(hd:d≤2/11) (he:e≤1/121)
  (hj:0≤j) (hr:r=9/11*j-278/1000*j^2)
  (hu:0<u-(9/11-j)*r-e*(2/11)-d*(9/11*j-j^2/2)
   -(9/11*j^2/2-278/1000*j^3/3)-e*(j-j^2/(2*(9/11)))):
  0<u-d*r-e*(2/11+j)-(9/11-2*(278/1000)*j)*r:=by
 rw[hr] at hu⊢
 norm_num at hu⊢
 linarith only[hu,sqNN j,pow_nonneg hj 3,
  mulLeR hd (sqNN j),
  mulLeR he (sqNN j)]
private lemma initialAbove {f d:ℝ→ℝ}{p:ℝ}
  (df:∀x,HD f (d x) x) (pos:0<f p)
  (up:∀t∈Icc p 0,f t=0→(∀s∈Icc p t,0≤f s)→0<d t):
  ∀t∈Icc p 0,0<f t:=by
 intro y hy
 by_contra! bad
 have cf:Cts f:=contIff.mpr λ x↦(df x).continuousAt
 have hc:=(ccIcc (a:=p) (b:=(0:ℝ))).inter_right
  (closedLe cf (cConst (y:=(0:ℝ))))
 obtain⟨t,⟨ht,ht'⟩,hm⟩:=hc.exists_isMinOn ⟨y,hy,bad⟩ cId.continuousOn
 have first (s:ℝ) (hs:s∈Ico p t):0<f s:=by
  by_contra! neg
  exact hs.2.not_ge (minIff.mp hm s ⟨⟨hs.1,hs.2.le.trans ht.2⟩,neg⟩)
 have zero:f t=0:=by
  apply leAnti ht'
  by_contra! lt
  obtain⟨s,hs,eq⟩:=intermediate_value_Ico' ht.1 cf.continuousOn
   (show(0:ℝ)∈Ioc (f t) (f p) from⟨lt,pos.le⟩)
  exact(first s hs).ne' eq
 have pre (s:ℝ) (hs:s∈Icc p t):0≤f s:=by
  rcases hs.2.eq_or_lt with h|h
  ·exact(argEq f h |>.trans zero).ge
  exact(first s ⟨hs.1,h⟩).le
 have hpt:p<t:=ht.1.lt_of_ne λ h↦pos.ne' ((argEq f h).trans zero)
 have hd:=up t ht zero pre
 obtain⟨x,hx,hs⟩:=(((df t).tendsto_slope_zero_left.eventually (ltNhd hd)).and
  (evMem.mpr (Ioo_mem_nhdsLT (subN.mpr hpt)))).exists
 have hpos:=first (t+x) ⟨by linarith only[hs.1],add_lt_of_neg_right _ hs.2⟩
 simp only[smEq,zero,subZ] at hx
 exact hx.not_ge (mulNP (inv_nonpos.mpr hs.2.le) hpos.le)
private lemma initialEnter {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w)
  (hh:0<h) (ha:h≤a) (hal:a≤1/11)
  {l p:ℝ}(hp:p∈Ioo l 0) (hlr:v l-h*w l=0)
  (force:a*h*w l<u l) (hr:∀t∈Ioo l 0,0<v t-h*w t)
  (low:∀t∈Icc l p,w t≤2/11):
  0<u p-(1-w p)*(v p-h*w p)-a*h*w p:=by
 let r:=λ t↦v t-h*w t
 let X:=λ t↦u t-(1-w t)*r t-a*h*w t
 let DX:=λ t↦r t^2+((a+h)*(1-w t)-a*h)*r t+a*h*w t*(1-w t)
 have dr (t:ℝ):HD r (u t-(a+h)*r t-a*h*w t) t:=by
  apply((z.dv t).sub ((z.dw t).const_mul h)).congr_deriv
  unfold r
  ring
 have hrl:r l=0:=hlr
 have base:0≤X l:=by
  dsimp only[X]
  rw[hrl]
  linarith only[force]
 have dX (t:ℝ):HD X (DX t) t:=by
  apply(((z.du t).sub (((z.dw t).const_sub 1).mul (dr t))).sub
   ((z.dw t).const_mul (a*h))).congr_deriv
  unfold DX r
  ring
 have st:SMOn X (Icc l p):=by
  have cx:=contIff.mpr λ t↦(dX t).continuousAt
  apply strictOnD (cvxIcc l p) cx.continuousOn
  intro t ht
  rw[intIcc] at ht
  rw[(dX t).deriv]
  have cl:=low t (ooInCc ht)
  have pw:=(z.pos t).2.2
  have pa:=hh.trans_le ha
  have pr:0< r t:=hr _ ⟨ht.1,ht.2.trans hp.2⟩
  have pw':0<1-w t:=by linarith only[cl]
  have hs:0<(a+h)*(1-w t)-a*h:=by
   linarith only[mulLeR cl (add_pos pa hh).le,
    mulLeR hal hh.le,pa,hh]
  exact add_pos (add_pos (powP pr 2) (mulP hs pr)) (by positivity)
 exact base.trans_lt (st ⟨leR,hp.1.le⟩ ⟨hp.1.le,leR⟩ hp.1)
lemma initial_crest {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w)
  (hh:0<h) (ha:h≤a) (hal:a≤1/11) (low:∃t,w t<2/11):
  483/1000≤v 0-h∧223/1000≤u 0:=by
 obtain⟨l,hl,hlw,hlr,hr,force⟩:=z.initial_rise hh ha low
 have cw:Cts w:=contIff.mpr λ t↦(z.dw t).continuousAt
 have monoW:SMOn w (Icc l 0):=by
  apply strictOnD (cvxIcc l 0) cw.continuousOn
  intro t ht
  rw[intIcc] at ht
  rw[(z.dw t).deriv]
  exact hr t ht
 obtain⟨p,hp,hwp⟩:=intermediate_value_Ioo hl cw.continuousOn
  (show(2:ℝ)/11∈Ioo (w l) (w 0) from⟨hlw,by rw[z.w0]; norm_num⟩)
 have hp':=ooInCc hp
 have small (t:ℝ) (ht:t∈Icc l p):w t≤2/11:=
  (monoW.monotoneOn ⟨ht.1,ht.2.trans hp'.2⟩ hp' ht.2).trans_eq hwp
 have hbase:=z.initialEnter hh ha hal hp hlr force hr small
 let r:=λ t↦v t-h*w t
 let J:=λ t↦w t-2/11
 let W:=λ t↦9/11*J t-278/1000*J t^2
 let f:=λ t↦r t-W t
 let F:=λ t↦u t-(9/11-J t)*r t-a*h*(2/11)
  -(a+h)*(9/11*J t-J t^2/2)-(9/11*J t^2/2-278/1000*J t^3/3)
  -a*h*(J t-J t^2/(2*(9/11)))
 let D:=λ t↦r t*(r t-W t)+a*h*(9/11-J t)*(2/11+J t-r t/(9/11))
 have dr (t:ℝ):HD r (u t-(a+h)*r t-a*h*w t) t:=by
  apply((z.dv t).sub ((z.dw t).const_mul h)).congr_deriv
  unfold r
  ring
 have dJ (t:ℝ):HD J (r t) t:=(z.dw t).sub_const (2/11)
 have df (t:ℝ):HD f
   (u t-(a+h)*r t-a*h*(2/11+J t)-(9/11-2*(278/1000)*J t)*r t) t:=by
  apply((dr t).sub (((dJ t).const_mul (9/11)).sub
   (((dJ t).pow 2).const_mul (278/1000)))).congr_deriv
  unfold J
  ring
 have dF (t:ℝ):HD F (D t) t:=by
  have Q:=((dJ t).pow 2)
  have d₁:=((z.du t).sub (((dJ t).const_sub (9/11)).mul (dr t))).sub_const (a*h*(2/11))
  have d₂:=(((dJ t).const_mul (9/11)).sub (Q.div_const 2)).const_mul (a+h)
  have d₃:=((Q.const_mul (9/11)).div_const 2).sub
   ((((dJ t).pow 3).const_mul (278/1000)).div_const 3)
  have d₄:=((dJ t).sub (Q.div_const (2*(9/11)))).const_mul (a*h)
  apply(((d₁.sub d₂).sub d₃).sub d₄).congr_deriv
  unfold D W J
  ring
 have start:0<F p:=by
  dsimp only[F,J,r]
  rw[hwp] at hbase⊢
  linarith only[hbase]
 have pos:0<f p:=by
  dsimp only[f,W,J,r]
  have x:=hr p hp
  rw[hwp] at x⊢
  linarith only[x]
 have he:a*h≤1/121:=by
  have h':=mulLe hal (ha.trans hal) hh.le (by norm_num)
  linarith only[h']
 have bounds (t:ℝ) (ht:t∈Icc p 0):0≤J t∧J t≤9/11:=by
  have ht':t∈Icc l 0:=⟨hp'.1.trans ht.1,ht.2⟩
  have low:=monoW.monotoneOn hp' ht' ht.1
  have high:=monoW.monotoneOn ht' ⟨hl,leR⟩ ht.2
  unfold J
  constructor
  ·linarith only[hwp,low]
  linarith only[z.w0,high]
 have growth (t:ℝ) (ht:t∈Icc p 0) (prev:∀x∈Icc p t,0≤f x):0<F t:=by
  have hm:MonotoneOn F (Icc p t):=by
   apply monoOnD (cvxIcc p t)
    (λ s _↦(dF s).continuousAt.continuousWithinAt) (λ s _↦(dF s).hasDerivWithinAt)
   intro s hs
   have hy:s∈Icc p t:=intSub hs
   obtain⟨lo,hi⟩:=bounds s ⟨hy.1,hy.2.trans ht.2⟩
   exact initStep1 (mulNN (hh.trans_le ha).le hh.le) he lo hi (subNN.mp (prev s hy))
  exact start.trans_le (hm ⟨leR,ht.1⟩ ⟨ht.1,leR⟩ ht.1)
 have keep:∀t∈Icc p 0,0<f t:=by
  apply initialAbove df pos
  intro t ht ht0 prev
  exact initStep2 (by linarith only[ha,hal]) he (bounds t ht).1 (subEq.mp ht0)
   (growth t ht prev)
 have hz:(0:ℝ)∈Icc p 0:=⟨hp'.2,leR⟩
 constructor
 ·have rise:=keep 0 hz
  dsimp only[f,r,W,J] at rise
  rw[z.w0] at rise
  linarith only[rise]
 have ht:=growth 0 hz (λ x hx↦(keep x hx).le)
 dsimp only[F,J] at ht
 rw[z.w0] at ht
 linarith only[ht,hh,ha,mulP (hh.trans_le ha) hh]
end HG.FC
end
section
namespace HG
open Set Real MeasureTheory
namespace Initial
private lemma inc {f g:ℝ→ℝ}{s t:ℝ}(hst:s≤t)
  (hf:∀y,HD f (g y) y)
  (hg:∀y∈Icc s t,0≤g y):f s≤f t:=by
 have m:MonotoneOn f (Icc s t):=by
  refine monoOnD (cvxIcc s t)
   (λ x _↦(hf x).continuousAt.continuousWithinAt)
   (λ x _↦(hf x).hasDerivWithinAt) ?_
  exact λ x hx↦hg x (intSub hx)
 exact m ⟨leR,hst⟩ ⟨hst,leR⟩ hst
private lemma de (k t:ℝ):HD (λ x↦exp (k*x)) (exp (k*t)*k) t:=by
 simpa using((dId t).const_mul k).exp
private def I (k t:ℝ):=∫ y in (0:ℝ)..t,exp (-k*y)
private lemma ci (k:ℝ):Cts (λ x↦exp (-k*x)):=
 contIff.mpr λ x↦(de (-k) x).continuousAt
private lemma di (k t:ℝ):HD (I k) (exp (-k*t)) t:=
 intDer ((ci k).intervalIntegrable 0 t)
  ((ci k).stronglyMeasurableAtFilter _ _) (ci k).continuousAt
private lemma kernel {k t:ℝ}(hk:0≤k) (ht:0≤t):
  t*exp (-k*t)≤I k t∧t/(1+k*t)≤I k t:=by
 have h₁:t*exp (-k*t)≤I k t:=by
  have b:=intMono (μ:=volume) ht
   (intConst (c:=exp (-k*t))) ((ci k).intervalIntegrable 0 t)
   (λ x hx↦expLe.mpr (mulLeNL hx.2 (neg_nonpos.mpr hk)))
  simpa only[I,intC,subZ,smEq] using b
 refine⟨h₁,?_⟩
 have c:Cts (λ x↦exp (-k*x)*(-k)):=(ci k).mul cConst
 have eq:=intFTC
  (a:=0) (b:=t) (λ y _↦de (-k) y) (c.intervalIntegrable 0 t)
 rw[intervalIntegral.integral_mul_const,mulZ,expZ] at eq
 change I k t*(-k)=_ at eq
 rw[divLe (by positivity)]
 linarith only[h₁,argEq (λ z:ℝ↦t*z) eq]
private def J (a h t:ℝ):=1+483/1000*I (a-h) t
private lemma dj (a h t:ℝ):
  HD (J a h) (483/1000*exp (-(a-h)*t)) t:=
 ((di (a-h) t).const_mul _).const_add _
private lemma j0 (a h:ℝ):J a h 0=1:=by simp[J,I]
private lemma response {a h:ℝ}{u v w:ℝ→ℝ}
  (dv:∀t,HD v (u t-a*v t) t)
  (dw:∀t,HD w (v t-h*w t) t)
  (pu:∀t,0≤u t)
  (vc:483/1000≤v 0) (wc:w 0=1)
  {t:ℝ}(ht:0≤t):J a h t≤w t*exp (h*t):=by
 have derV (x:ℝ):HD (λ z↦v z*exp (a*z)) (u x*exp (a*x)) x:=by
  apply((dv x).mul (de a x)).congr_deriv
  ring
 have hv (x:ℝ) (hx:0≤x):483/1000≤v x*exp (a*x):=by
  have c:=inc hx derV (λ y _↦mulNN (pu y) (expNN _))
  exact vc.trans (by simpa using c:v 0≤v x*exp (a*x))
 let F:=λ x↦w x*exp (h*x)-J a h x
 let G:=λ x↦v x*exp (h*x)-483/1000*exp (-(a-h)*x)
 have derW (x:ℝ):HD F (G x) x:=by
  apply(((dw x).mul (de h x)).sub (dj a h x)).congr_deriv
  unfold G
  ring
 have pos (x:ℝ) (hx:x∈Icc 0 t):0≤G x:=by
  have hx':=mulLeR (hv x hx.1) (expNN (-(a-h)*x))
  rw[mulA (v x),←expAdd,show a*x+-(a-h)*x=h*x by ring] at hx'
  exact subNN.mpr hx'
 have h₀:F 0=0:=by simp[F,j0,wc]
 exact subNN.mp (h₀▸inc ht derW pos)
private lemma between {a h b c s t r:ℝ}(hh:0<h) (hha:h≤a)
  (hb:0≤b) (hc:0≤c) (hs:0≤s) (ht:t∈Icc s r)
  (left:(b+c*s)*exp (h*s)≤J a h s)
  (right:(b+c*r)*exp (h*r)≤J a h r):
  (b+c*t)*exp (h*t)≤J a h t:=by
 let f:=λ y↦J a h y-(b+c*y)*exp (h*y)
 let g:=λ y↦483/1000*exp (-(a-h)*y)-(c+(b+c*y)*h)*exp (h*y)
 have df (y:ℝ):HD f (g y) y:=by
  apply((dj a h y).sub ((((dId y).const_mul c).const_add b).mul
   (de h y))).congr_deriv
  unfold g
  ring
 have anti {x y:ℝ}(hx:0≤x) (hxy:x≤y):g y≤g x:=by
  have hy:=hx.trans hxy
  have hm:c+(b+c*x)*h≤c+(b+c*y)*h:=
   addLe leR (mulLeR
    (addLe leR (mulLeL hxy hc)) hh.le)
  exact sub_le_sub
   (mulLeL (expLe.mpr
    (mulLeNL hxy (by linarith))) (by norm_num))
   (mulLe hm (expLe.mpr (mulLeL hxy hh.le))
    (expNN _) (by positivity))
 apply subNN.mp
 rcases le_total 0 (g t) with h|h
 ·exact(subNN.mpr left).trans
   (inc ht.1 df (λ _ hy↦h.trans (anti (hs.trans hy.1) hy.2)))
 ·have h₂:=inc ht.2 (λ y↦(df y).neg)
   (λ _ hy↦neg_nonneg.mpr ((anti (hs.trans ht.1) hy.1).trans h))
  exact(subNN.mpr right).trans (neg_le_neg_iff.mp h₂)
private lemma exp4:exp (4/11)≤1465/1000:=by
 have e:exp (1/11)≤11/10:=
  (expBound (by norm_num) (by norm_num)).trans (by norm_num)
 rw[show(4/11:ℝ)=(4:ℕ)*(1/11:ℝ) by norm_num,expNat]
 exact(powLeL (expNN _) e 4).trans (by norm_num)
private lemma exp125:exp (125/100)≤35/10:=by
 apply(pow_le_pow_iff_left₀ (expNN _) (by norm_num:(0:ℝ)≤35/10)
  (by norm_num:(4:ℕ)≠0)).mp
 rw[←expNat,show(4:ℕ)*(125/100:ℝ)=(5:ℕ)*(1:ℝ) by norm_num,expNat]
 exact(powLeL (expNN _) eUpper.le 5).trans (by norm_num)
private lemma middle {a h:ℝ}(hha:h≤a) (ha:a≤1/11):
  2*exp (h*4)≤J a h 4:=by
 have h₁:2*exp (a*4)≤1+483/1000*4:=by
  have hi:=(expLe.mpr (by linarith:a*4≤4/11)).trans exp4
  linarith only[hi]
 have h₂:=mulLeR h₁ (expNN (-(a-h)*4))
 rw[mulA,←expAdd,show a*4+-(a-h)*4=h*4 by ring] at h₂
 have h₃:=exp_le_one_iff.mpr (by linarith:-(a-h)*4≤0)
 unfold J
 linarith only[h₂,h₃,(kernel (subNN.mpr hha) (by norm_num:(0:ℝ)≤4)).1]
private lemma last {a h s:ℝ}(hh:0<h) (hha:h≤a) (ha:a≤1/11)
  (hs:s=(125/100)/h):18/10*exp (h*s)≤J a h s:=by
 have s0:0≤s:=by rw[hs]; positivity
 have hst:h*s=125/100:=by rw[hs,mulDiv _ hh.ne']
 have hk:=subNN.mpr hha
 have h₁:11≤s/(1+(a-h)*s):=by
  rw[leDiv (by positivity)]
  linarith only[hst,mulLeR ha s0]
 unfold J
 rw[hst]
 linarith only[h₁.trans (kernel hk s0).2,exp125]
private lemma integral_bound {h t₀:ℝ}{w:ℝ→ℝ}(hh:0<h) (hb:h≤1/11)
  (ht:t₀=(125/100)/h) (cw:Cts w)
  (early:∀t∈Icc (0:ℝ) 4,1+25/100*t≤w t)
  (late:∀t∈Icc (4:ℝ) t₀,18/10≤w t):
  (864/1000)/h≤∫ t in (0:ℝ)..t₀,w t-1:=by
 have ht₀:4≤t₀:=by rw[ht,leDiv hh]; linarith only[hb]
 have ci:Cts (λ t↦w t-1):=cw.sub cConst
 have cu:Cts (λ t:ℝ↦25/100*t):=cConst.mul continuous_id'
 have du (x:ℝ):HD (λ y↦y^2/8) (25/100*x) x:=by
  apply(((dId x).pow 2).div_const 8).congr_deriv
  ring
 have e:=intMono (μ:=volume) (by norm_num:(0:ℝ)≤4)
  (cu.intervalIntegrable 0 4) (ci.intervalIntegrable 0 4)
  (λ t ht↦by linarith only[early t ht])
 rw[intFTC (λ y _↦du y)
   (cu.intervalIntegrable 0 4)] at e
 have l:=intMono (μ:=volume) ht₀
  (intConst (c:=(8/10:ℝ))) (ci.intervalIntegrable 4 t₀)
  (λ t ht↦by linarith only[late t ht])
 rw[intC,smEq] at l
 rw[←intAdj
  (ci.intervalIntegrable 0 4) (ci.intervalIntegrable 4 t₀)]
 refine leT ?_ (addLe e l)
 rw[ht]
 field_simp
 linarith only[hb]
end Initial
lemma initial_envelope {a h t₀:ℝ}{u v w:ℝ→ℝ}
  (hh:0<h) (hha:h≤a) (ha:a≤1/11) (ht:t₀=(125/100)/h)
  (eqs:∀t,HD u ((1-w t)*u t) t∧HD v (u t-a*v t) t∧
   HD w (v t-h*w t) t)
  (pos:∀t,0≤u t∧0≤v t∧0≤w t)
  (vc:483/1000≤v 0-h) (wc:w 0=1):
  (∀t∈Icc (0:ℝ) 4,1+25/100*t≤w t)∧
  (∀t∈Icc (4:ℝ) t₀,18/10≤w t):=by
 have mid:=Initial.middle hha ha
 have low:=λ {t:ℝ}(h₀:0≤t)↦Initial.response
  (λ x↦(eqs x).2.1) (λ x↦(eqs x).2.2) (λ x↦(pos x).1)
  (by linarith only[vc,hh]) wc h₀
 constructor
 ·intro t hx
  apply(mulLeIffL (expP (h*t))).mp
  refine leT ?_ (low hx.1)
  apply Initial.between hh hha (by norm_num) (by norm_num) leR hx
  ·simp[Initial.j0]
  ·linarith only[mid]
 ·intro t hx
  apply(mulLeIffL (expP (h*t))).mp
  refine leT ?_ (low (by linarith only[hx.1]))
  have L:=Initial.last hh hha ha ht
  have outer:=Initial.between (b:=18/10) (c:=0) hh hha
   (by norm_num) leR (by norm_num:(0:ℝ)≤4) hx
   (by linarith only[mid,expP (h*4)]) (by simpa using L)
  simpa using outer
lemma initResp {a h t₀:ℝ}{u v w:ℝ→ℝ}
  (hh:0<h) (hha:h≤a) (ha:a≤1/11) (ht:t₀=(125/100)/h)
  (eqs:∀t,HD u ((1-w t)*u t) t∧HD v (u t-a*v t) t∧
   HD w (v t-h*w t) t)
  (pos:∀t,0≤u t∧0≤v t∧0≤w t)
  (vc:483/1000≤v 0-h) (wc:w 0=1):
  (∀t∈Icc (0:ℝ) 3,1≤w t)∧1<w t₀∧
  (864/1000)/h≤∫ t in (0:ℝ)..t₀,w t-1:=by
 obtain⟨e,l⟩:=initial_envelope hh hha ha ht eqs pos vc wc
 have hb:=hha.trans ha
 have ht₀:4≤t₀:=by rw[ht,leDiv hh]; linarith only[hb]
 have cw:Cts w:=contIff.mpr λ x↦(eqs x).2.2.continuousAt
 refine⟨?_,ltLe (by norm_num) (l t₀ ⟨ht₀,leR⟩),
  Initial.integral_bound hh hb ht cw e l⟩
 intro t hx
 linarith only[hx.1,e t ⟨hx.1,hx.2.trans (by norm_num)⟩]
end HG
end
section
namespace HG
structure Gap (a h s t:ℝ) (u v w:Fn) where
 W:Fn
 N:Fn
 D:Fn
 left:W s=w s
 n0:N s=w s+v s/a
 dN:∀x,HD N (-h*W x) x
 dW:∀x,HD W (D x) x
 mono:AntitoneOn (λ x↦Real.exp (h*x)*D x) (Set.Icc s t)
 lower:∀x∈Set.Icc s t,W x≤w x
 right:N t≤36/1000
 finish:(∀x∈Set.Icc s t,u x≤(12/1000)*a*h)→w t<5/100
end HG
end
section
namespace HG.FC
open Real Set MeasureTheory High
private lemma line0:913/1000≤exp (-(431/4800)):=by
 have h:2483/1000≤exp (4369/4800):=by
  refine leT ?_ (sumExp (by norm_num) 7)
  simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
  norm_num
 rw[show-(431/4800:ℝ)=4369/4800-1 by norm_num,exp_sub,leDiv (expP _)]
 linarith only[h,eUpper]
private lemma line1:494/1000≤exp (-(5623/8000)):=by
 have h:1344/1000≤exp (2377/8000):=by
  refine leT ?_ (sumExp (by norm_num) 5)
  simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
  norm_num
 rw[show-(5623/8000:ℝ)=2377/8000-1 by norm_num,exp_sub,leDiv (expP _)]
 linarith only[h,eUpper]
private lemma line2:118/1000≤exp (-(51203/24000)):=by
 have h:2375/1000≤exp (20797/24000):=by
  refine leT ?_ (sumExp (by norm_num) 7)
  simp_rw[Finset.sum_range_succ,Nat.factorial_succ]
  norm_num
 rw[show-(51203/24000:ℝ)=20797/24000-(3:ℕ)*(1:ℝ) by norm_num,
  exp_sub,expNat,leDiv (by positivity)]
 linarith only[h,powLeL (expNN 1) eUpper.le 3]
private lemma initial_tangent {u:ℝ→ℝ}{r C:ℝ}
  (hu:Cts u) (hr:483/1000≤r) (hr':r≤1)
  (hc:223/1000≤C) (hc':C≤12/10)
  (low:∀t∈Icc (0:ℝ) 3,C*exp (-(r*t^2/2+C*t^3/6))≤u t):
  823/1000< r+∫ t in (0:ℝ)..3,u t:=by
 have hc0:0≤C:=by linarith only[hc]
 have p0:=post_piece (s:=0) hu hc0 (by norm_num) (by norm_num) (by norm_num) line0 low
 have p1:=post_piece (s:=1) hu hc0 (by norm_num) (by norm_num) (by norm_num) line1 low
 have p2:=post_piece (s:=2) hu hc0 (by norm_num) (by norm_num) (by norm_num) line2 low
 rw[zeroAdd] at p0
 rw[show(1:ℝ)+1=2 by norm_num] at p1
 rw[show(2:ℝ)+1=3 by norm_num] at p2
 rw[←intAdj
  (hu.intervalIntegrable 0 2) (hu.intervalIntegrable 2 3),
  ←intAdj
  (hu.intervalIntegrable 0 1) (hu.intervalIntegrable 1 2)]
 unfold post_prim at p0 p1 p2
 linarith only[p0,p1,p2,hr,hc,
  mulNN (subNN.mpr hc) (subNN.mpr hr'),
  mulNN (subNN.mpr hc) (subNN.mpr hc')]
lemma initial_mass {a h T s:ℝ}{u v w:Fn}(z:FC a h T u v w) (hh:0<h) (ha:h≤a) (hal:a≤1/11) (hs:3≤s)
  (hr:483/1000≤v 0-h) (hc:223/1000≤u 0)
  (after:∀t∈Icc (0:ℝ) 3,1≤w t):
  u 0≤12/10∧10≤1+(v 0+(∫ x in (0:ℝ)..s,u x))/a:=by
 have pa:=hh.trans_le ha
 have uv:=filter_bound z.posT pa z.pu z.pv z.du z.dv
  (λ t↦mulLeOneL (z.pos t).1.le (subLe 1 (z.pos t).2.2.le))
 have vw:=filter_bound z.posT hh z.pv z.pw z.dv z.dw
  (λ t↦by linarith only[uv t]) 0
 rw[z.w0,mul_one] at vw
 have hr':v 0-h≤1:=by linarith only[vw]
 have hv:v 0≤12/11:=by linarith only[vw,ha,hal]
 have hc':u 0≤12/10:=by
  linarith only[uv 0,hv,mulLeR hal (z.pos 0).2.1.le]
 have cu:Cts u:=contIff.mpr λ x↦(z.du x).continuousAt
 have low:=initial_tangent cu hr hr' hc hc' (post_lower z hh ha after)
 refine⟨hc',?_⟩
 rw[←intAdj
  (cu.intervalIntegrable 0 3) (cu.intervalIntegrable 3 s),←sub_le_iff_le_add',
  leDiv pa]
 linarith only[hal,hh,low,intNN (μ:=volume)
  (f:=u) hs (λ x _↦(z.pos x).1.le)]
lemma initial_balance {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (pa:0<a) (s:ℝ):
  w s+v s/a+h*(∫ x in (0:ℝ)..s,w x)=
   1+(v 0+(∫ x in (0:ℝ)..s,u x))/a:=by
 have cu:Cts u:=contIff.mpr λ x↦(z.du x).continuousAt
 have cw:Cts w:=contIff.mpr λ x↦(z.dw x).continuousAt
 have der (t:ℝ):HD (λ t↦w t+v t/a) (u t/a-h*w t) t:=by
  apply((z.dw t).add ((z.dv t).div_const a)).congr_deriv
  field_simp
  ring
 have c:Cts (λ t↦h*w t):=cConst.mul cw
 have cf:Cts (λ t↦u t/a-h*w t):=(cu.div_const a).sub c
 have eq:=intFTC
  (λ t _↦der t) (cf.intervalIntegrable 0 s)
 rw[intDiff ((cu.div_const a).intervalIntegrable 0 s)
  (c.intervalIntegrable 0 s),intDiv,
  intCMul,z.w0] at eq
 rw[add_div]
 linarith only[eq]
lemma final_balance {a h T s t:ℝ}{u v w:Fn}(z:FC a h T u v w) {M:ℝ}(g:Gap a h s t u v w)
  (ht:t=(M-9/10)/h) (hh:0<h)
  (eq:w s+v s/a+h*(∫ x in (0:ℝ)..s,w x)=M):
  864/1000≤h*((∫ x in (0:ℝ)..s,w x-1)+∫ x in s..t,g.W x-1):=by
 have cw:Cts w:=contIff.mpr λ x↦(z.dw x).continuousAt
 have cW:Cts g.W:=contIff.mpr λ x↦(g.dW x).continuousAt
 have c:Cts (λ x↦-h*g.W x):=cConst.mul cW
 have d:=intFTC
  (λ x _↦g.dN x) (c.intervalIntegrable s t)
 rw[intCMul,g.n0] at d
 rw[intDiff (cw.intervalIntegrable 0 s) intConst,
  intDiff (cW.intervalIntegrable s t) intConst,
  intC,intC,
  smEq,smEq]
 linarith only[d,g.right,eq,(eq_div_iff hh.ne').mp ht]
end HG.FC
end
section
namespace HG.FC
open Real Set MeasureTheory
private lemma comparison {f g p q:Fn}{k s t:ℝ}
  (df:∀x,HD f (p x-k*f x) x)
  (dg:∀x,HD g (q x-k*g x) x)
  (h0:f s≤g s) (hd:∀x∈Icc s t,p x≤q x):
  ∀x∈Icc s t,f x≤g x:=by
 let F:=λ x↦exp (k*x)*(g x-f x)
 have d (x:ℝ):HD F (exp (k*x)*(q x-p x)) x:=by
  apply(((dId x).const_mul k).exp.mul ((dg x).sub (df x))).congr_deriv
  simp only[Pi.sub_apply]
  ring
 have c:Cts F:=contIff.mpr λ x↦(d x).continuousAt
 have mono:=monoOnD (cvxIcc s t) c.continuousOn
  (f':=λ x↦exp (k*x)*(q x-p x)) (λ x _↦(d x).hasDerivWithinAt)
  (λ x hx↦mulNN (expP _).le (subNN.mpr (hd x (intSub hx))))
 intro x hx
 have hF:0≤F s:=mulNN (expP _).le (subNN.mpr h0)
 have hn:=hF.trans (mono ⟨leR,hx.1.trans hx.2⟩ hx hx.1)
 exact subNN.mp (nnMulR hn (expP _))
private lemma residual_numeric {M:ℝ}(hm:10≤M):
  M*(1+(M-215/100))*exp (-(M-215/100))≤36/1000:=by
 have e:2460≤exp (785/100):=by
  have h:271/100≤exp 1:=by linarith only[exp_one_gt_d9]
  have h8:=powLeL (by norm_num:(0:ℝ)≤271/100) h 8
  rw[show(785:ℝ)/100=(8:ℕ)*(1:ℝ)+(-(15/100)) by norm_num,expAdd,expNat]
  exact leT (by norm_num)
   (mulLe h8 (oneExp (-(15/100))) (by norm_num) (by positivity))
 have hx:0≤M-10:=by linarith only[hm]
 have hq:=quadratic_le_exp_of_nonneg hx
 have hproduct:=mulLe hq e (by norm_num) (expP _).le
 rw[←expAdd,show M-10+785/100=M-215/100 by ring] at hproduct
 rw[exp_neg,←div_eq_mul_inv,divLe (expP _)]
 linarith only[hproduct,hx,sqNN (M-10)]
private lemma free_filter {V:Fn}(cV:Cts V) (h s w₀:ℝ):
  ∃W:Fn,W s=w₀∧∀x,HD W (V x-h*W x) x:=by
 let g:=λ x↦exp (h*x)*V x
 let J:=λ x↦∫ r in s..x,g r
 let W:=λ x↦exp (-(h*x))*(exp (h*s)*w₀+J x)
 have cg:Cts g:=(cConst.mul cId).rexp.mul cV
 have dJ (x:ℝ):HD J (g x) x:=
  intDer (cg.intervalIntegrable s x)
   (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
 refine⟨W,?_,?_⟩
 ·have j:J s=0:=by simp[J]
  unfold W
  rw[j,addZ,←mulA,←expAdd,neg_add_cancel,expZ,oneM]
 intro x
 apply(((dId x).const_mul h).neg.exp.mul
  ((dJ x).const_add (exp (h*s)*w₀))).congr_deriv
 have e:exp (-(h*x))*exp (h*x)=1:=by rw[←expAdd,neg_add_cancel,expZ]
 unfold W g
 linear_combination V x*e
private lemma residual_bound {V N:Fn}{a h s t M:ℝ}
  (hh:0<h) (ha:h≤a) (hm:10≤M) (hs:s=(125/100)/h)
  (ht:t=(M-9/10)/h) (hn:N s≤M)
  (hv:∀x,V x=V s*exp (-(a*(x-s))))
  (hv0:V s/a≤N s)
  (dN:∀x,HD N (h*(V x/a)-h*N x) x):
  N t≤36/1000:=by
 let B:=λ x↦M*(1+h*(x-s))*exp (-(h*(x-s)))
 have dB (x:ℝ):HD B (h*(M*exp (-(h*(x-s))))-h*B x) x:=by
  have dx:=((dId x).sub_const s).const_mul h
  apply(((dx.const_add 1).const_mul M).mul dx.neg.exp).congr_deriv
  unfold B
  simp only[Pi.neg_apply]
  ring
 have bs:B s=M:=by simp[B]
 have hst:s≤t:=by
  rw[hs,ht]
  exact divLeR (by linarith only[hm]) hh.le
 have hle:N t≤B t:=by
  refine comparison (p:=λ x↦h*(V x/a)) (q:=λ x↦h*(M*exp (-(h*(x-s)))))
   dN dB (hn.trans_eq bs.symm) ?_ t ⟨hst,leR⟩
  intro x hx
  have he:exp (-(a*(x-s)))≤exp (-(h*(x-s))):=
   expLe.mpr (neg_le_neg (mulLeR ha (subNN.mpr hx.1)))
  apply mulLeL _ hh.le
  rw[hv x,mul_div_right_comm]
  exact mulLe (hv0.trans hn) he (expP _).le (by linarith only[hm])
 have e:h*(t-s)=M-215/100:=by
  rw[ht,hs,mul_sub,mulDiv _ hh.ne',mulDiv _ hh.ne']
  ring
 apply hle.trans
 unfold B
 rw[e]
 exact residual_numeric hm
private lemma free_mono {V W:Fn}{a h s t:ℝ}
  (pa:0<a) (pv:∀x,0<V x)
  (dV:∀x,HD V (-a*V x) x)
  (dW:∀x,HD W (V x-h*W x) x):
  AntitoneOn (λ x↦exp (h*x)*(V x-h*W x)) (Icc s t):=by
 let F:=λ x↦exp (h*x)*(V x-h*W x)
 have dF (x:ℝ):HD F (-(exp (h*x)*a*V x)) x:=by
  apply(((dId x).const_mul h).exp.mul
   ((dV x).sub ((dW x).const_mul h))).congr_deriv
  simp only[Pi.sub_apply]
  ring
 have cf:Cts F:=contIff.mpr λ x↦(dF x).continuousAt
 exact antiOnD (cvxIcc s t) cf.continuousOn
  (f':=λ x↦-(exp (h*x)*a*V x)) (λ x _↦(dF x).hasDerivWithinAt)
  (λ x _↦neg_nonpos.mpr (mulP (mulP (expP _) pa) (pv x)).le)
lemma residual {a h T s t M:ℝ}{u v w:Fn}(z:FC a h T u v w)
  (hh:0<h) (ha:h≤a) (hm:10≤M) (hs:s=(125/100)/h)
  (ht:t=(M-9/10)/h) (hn:w s+v s/a≤M):Nonempty (Gap a h s t u v w):=by
 have pa:=hh.trans_le ha
 let V:=λ x↦v s*exp (-(a*(x-s)))
 have vs:V s=v s:=by simp[V]
 have pv (x:ℝ):0<V x:=mulP (z.pos s).2.1 (expP _)
 have dV (x:ℝ):HD V (-a*V x) x:=by
  apply(((((dId x).sub_const s).const_mul a).neg.exp).const_mul (v s)).congr_deriv
  unfold V
  simp only[Pi.neg_apply]
  ring
 have dV₀ (x:ℝ):HD V (0-a*V x) x:=by
  simpa only[zero_sub,neg_mul] using dV x
 have cV:Cts V:=contIff.mpr λ x↦(dV x).continuousAt
 obtain⟨W,ws,dW⟩:=free_filter cV h s (w s)
 let N:=λ x↦W x+V x/a
 have ns:N s=w s+v s/a:=by unfold N; rw[vs,ws]
 have dN (x:ℝ):HD N (-h*W x) x:=by
  apply((dW x).add ((dV x).div_const a)).congr_deriv
  field_simp
  ring
 have bound:N t≤36/1000:=by
  refine residual_bound (V:=V) hh ha hm hs ht (ns.le.trans hn) ?_ ?_ ?_
  ·intro x
   rw[vs]
  ·exact le_add_of_nonneg_left ((z.pos s).2.2.le.trans_eq ws.symm)
  ·intro x
   apply(dN x).congr_deriv
   unfold N
   ring
 have hst:s≤t:=by
  rw[hs,ht]
  exact divLeR (by linarith only[hm]) hh.le
 have lowV:∀x∈Icc s t,V x≤v x:=
  comparison (p:=λ _↦0) dV₀ z.dv vs.le (λ x _↦(z.pos x).1.le)
 have lowW:∀x∈Icc s t,W x≤w x:=
  comparison dW z.dw ws.le lowV
 refine⟨⟨W,N,(λ x↦V x-h*W x),ws,ns,dN,dW,free_mono pa pv dV dW,lowW,bound,?_⟩⟩
 intro small
 have highV:∀x∈Icc s t,v x-12/1000*h≤V x:=by
  apply comparison (f:=λ x↦v x-12/1000*h) (p:=λ x↦u x-12/1000*a*h)
   (q:=λ _↦0) _ dV₀ _ (λ x hx↦sub_nonpos.mpr (small x hx))
  ·intro x
   apply((z.dv x).sub_const _).congr_deriv
   ring
  ·rw[vs]
   linarith only[hh]
 have highW:∀x∈Icc s t,w x-12/1000≤W x:=by
  apply comparison (f:=λ x↦w x-12/1000) (p:=λ x↦v x-12/1000*h)
   _ dW _ highV
  ·intro x
   apply((z.dw x).sub_const _).congr_deriv
   ring
  ·rw[ws]
   linarith
 unfold N at bound
 linarith only[highW t ⟨hst,leR⟩,bound,divP (pv t) pa]
end HG.FC
end
section
namespace HG
open Set Real
lemma endpoints {W D:Fn}{h l t:ℝ}
  (dW:∀x,HD W (D x) x)
  (mono:AntitoneOn (λ x↦exp (h*x)*D x) (Icc l t))
  {r:ℝ}(hr:r∈Icc l t):W l≤W r∨W t≤W r:=by
 rcases le_total 0 (D r) with ge|le
 ·left
  have up:MonotoneOn W (Icc l r):=by
   refine monoOnD (cvxIcc l r)
    (λ x _↦(dW x).continuousAt.continuousWithinAt)
    (λ x _↦(dW x).hasDerivWithinAt) ?_
   intro x hx
   have hs:x∈Icc l r:=intSub hx
   exact nnMulR
    ((mulNN (expP (h*r)).le ge).trans
     (mono ⟨hs.1,hs.2.trans hr.2⟩ hr hs.2)) (expP _)
  exact up ⟨leR,hr.1⟩ ⟨hr.1,leR⟩ hr.1
 ·right
  have down:AntitoneOn W (Icc r t):=by
   refine antiOnD (cvxIcc r t)
    (λ x _↦(dW x).continuousAt.continuousWithinAt)
    (λ x _↦(dW x).hasDerivWithinAt) ?_
   intro x hx
   have hs:x∈Icc r t:=intSub hx
   exact nonpos_of_mul_nonpos_right
    ((mono hr ⟨hr.1.trans hs.1,hs.2⟩ hs.1).trans
     (mulNP' (expP _).le le)) (expP _)
  exact down ⟨leR,hr.2⟩ ⟨hr.2,leR⟩ hr.2
lemma integral_endpoints {W D:Fn}{h l t:ℝ}
  (hw:1≤W l) (dW:∀x,HD W (D x) x)
  (mono:AntitoneOn (λ x↦exp (h*x)*D x) (Icc l t))
  {r:ℝ}(hr:r∈Icc l t):
  (0≤∫ x in l..r,W x-1)∨
  (∫ x in l..t,W x-1)≤∫ x in l..r,W x-1:=by
 rcases le_or_gt 1 (W r) with ge|lt
 ·left
  apply intNN hr.1
  intro x hx
  have sub:Icc l r⊆Icc l t:=Icc_subset_Icc leR hr.2
  exact subNN.mpr ((endpoints dW (mono.mono sub) hx).elim hw.trans ge.trans)
 ·right
  have cw:Cts W:=contIff.mpr λ x↦(dW x).continuousAt
  have p:0≤∫ x in r..t,-(W x-1):=by
   apply intNN hr.2
   intro x hx
   have sub:Icc l x⊆Icc l t:=Icc_subset_Icc leR hx.2
   have e:=endpoints dW (mono.mono sub) (show r∈Icc l x from⟨hr.1,hx.1⟩)
   exact neg_nonneg.mpr (sub_nonpos.mpr
    ((e.resolve_left (λ g↦lt.not_ge (hw.trans g))).trans lt.le))
  rw[intNeg,neg_nonneg] at p
  rw[←intAdj
   ((show Cts (λ x↦W x-1) from cw.sub cConst).intervalIntegrable l r)
   ((show Cts (λ x↦W x-1) from cw.sub cConst).intervalIntegrable r t)]
  exact add_le_of_nonpos_right p
private lemma exponential_square {x:ℝ}(hx:11≤x):
  (10*x)^2<exp (864/1000*x):=by
 have h₁:110<exp (432/1000*11):=by
  have he:271/100≤exp 1:=by linarith only[exp_one_gt_d9]
  have h₄:=powLeL (by norm_num:(0:ℝ)≤271/100) he 4
  have h₈:=powLeL (by norm_num:(0:ℝ)≤94/1000+1)
   (oneExp (94/1000)) 8
  rw[show(432:ℝ)/1000*11=(4:ℕ)*(1:ℝ)+(8:ℕ)*(94/1000:ℝ) by norm_num,
   expAdd,expNat,expNat]
  exact ltLe (by norm_num:(110:ℝ)<(271/100)^4*(94/1000+1)^8)
   (mulLe h₄ h₈ (by norm_num) (by positivity))
 have h₂:10*x<exp (432/1000*x):=by
  rw[show 432/1000*x=432/1000*11+432/1000*(x-11) by ring,expAdd]
  have e:=mulLtR h₁ (expP (432/1000*(x-11)))
  linarith only[hx,e,oneExp (432/1000*(x-11))]
 rw[show 864/1000*x=(2:ℕ)*(432/1000*x) by norm_num; ring,expNat]
 exact pow_lt_pow_left₀ h₂ (by linarith only[hx]) (by norm_num)
private lemma exponential_decay {h a:ℝ}(hh:0<h) (ha:h≤a) (ha':a≤1/11):
  12/10*exp (-(864/1000/h))<12/1000*a*h:=by
 have hx:11≤1/h:=(leDiv hh).mpr (by linarith only[ha,ha'])
 have big:100<h^2*exp (864/1000/h):=by
  have e:=mulLtL (exponential_square hx) (powP hh 2)
  rw[show 864/1000*(1/h)=864/1000/h by ring] at e
  refine lt_of_eq_of_lt ?_ e
  field_simp
  ring
 rw[exp_neg,←div_eq_mul_inv,divLt (expP _)]
 have g:=mulLeR (mulLeR ha hh.le)
  (expP (864/1000/h)).le
 linarith only[big,g]
lemma small_interval {u w W D:Fn}{a h t₀ t:ℝ}
  (hh:0<h) (ha:h≤a) (ha':a≤1/11)
  (_ht:0≤t₀) (hw:1≤W t₀) (hc:u 0≤12/10)
  (hu:∀r,0<u r) (du:∀r,HD u ((1-w r)*u r) r)
  (cw:Cts w) (dW:∀x,HD W (D x) x)
  (mono:AntitoneOn (λ x↦exp (h*x)*D x) (Icc t₀ t))
  (le:∀r∈Icc t₀ t,W r≤w r)
  (e₁:864/1000≤h*(∫ r in 0..t₀,w r-1))
  (e₂:864/1000≤h*((∫ r in 0..t₀,w r-1)+∫ r in t₀..t,W r-1)):
  ∀r∈Icc t₀ t,u r≤12/1000*a*h:=by
 intro r hr
 have low:864/1000≤h*((∫ x in 0..t₀,w x-1)+∫ x in t₀..r,W x-1):=by
  rcases integral_endpoints hw dW mono hr with left|right
  ·exact e₁.trans (mulLeL (leAddR left) hh.le)
  ·exact e₂.trans (mulLeL (add_le_add_right right _) hh.le)
 have cW:Cts W:=contIff.mpr λ x↦(dW x).continuousAt
 have large:864/1000/h≤∫ x in 0..r,w x-1:=by
  rw[divLe hh,mulC _ h,
   ←intAdj
    ((show Cts (λ x↦w x-1) from cw.sub cConst).intervalIntegrable 0 t₀)
    ((show Cts (λ x↦w x-1) from cw.sub cConst).intervalIntegrable t₀ r)]
  refine low.trans (mulLeL (add_le_add_right ?_ _) hh.le)
  exact intMono hr.1 ((show Cts (λ x↦W x-1) from cW.sub cConst).intervalIntegrable _ _)
   ((show Cts (λ x↦w x-1) from cw.sub cConst).intervalIntegrable _ _)
   (λ x hx↦sub_le_sub (le x ⟨hx.1,hx.2.trans hr.2⟩) leR)
 have dlog (s:ℝ):HD (λ x↦-log (u x)) (w s-1) s:=by
  apply((du s).log (hu s).ne').neg.congr_deriv
  rw[mulDivR _ (hu s).ne',neg_sub]
 rw[intFTC (λ x _↦dlog x)
  ((show Cts (λ x↦w x-1) from cw.sub cConst).intervalIntegrable 0 r)] at large
 have hlog:log (u r)≤log (u 0)+-(864/1000/h):=by linarith only[large]
 have h:=expLe.mpr hlog
 rw[exp_log (hu r),expAdd,exp_log (hu 0)] at h
 exact(h.trans (mulLeR hc (expP _).le)).trans
  (exponential_decay hh ha ha').le
end HG
end
section
namespace HG.FC
open Set MeasureTheory
lemma depth {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w)
  (hh:0<h) (ha:h≤a) (hal:a≤1/11):∃t,w t<5/100:=by
 let s:=(125/100)/h
 have hs:3≤s:=by
  unfold s
  rw[leDiv hh]
  linarith only[ha,hal]
 have hs0:0≤s:=by linarith only[hs]
 obtain⟨hr,hc⟩:=z.initial_crest hh ha hal (z.initial_low hh ha hal)
 obtain⟨after,ws,start⟩:=initResp hh ha hal (show s=(125/100)/h by rfl)
  (λ t↦⟨z.du t,z.dv t,z.dw t⟩)
  (λ t↦⟨(z.pos t).1.le,(z.pos t).2.1.le,(z.pos t).2.2.le⟩) hr z.w0
 let M:=1+(v 0+(∫ x in (0:ℝ)..s,u x))/a
 let t:=(M-9/10)/h
 obtain⟨hc',hm⟩:=z.initial_mass hh ha hal hs hr hc after
 have mass:w s+v s/a+h*(∫ x in (0:ℝ)..s,w x)=M:=
  z.initial_balance (hh.trans_le ha) s
 have hn:w s+v s/a≤M:=(leAddR (mulNN hh.le
  (intNN hs0 (λ x _↦(z.pos x).2.2.le)))).trans_eq mass
 obtain⟨g⟩:=z.residual (s:=s) (t:=t) hh ha hm rfl rfl hn
 have left:864/1000≤h*(∫ x in (0:ℝ)..s,w x-1):=by
  rw[mulC h]
  exact(divLe hh).mp start
 have right:=z.final_balance g rfl hh mass
 have cw:Cts w:=contIff.mpr λ x↦(z.dw x).continuousAt
 refine⟨t,g.finish ?_⟩
 exact small_interval hh ha hal hs0 (ws.le.trans_eq g.left.symm)
  hc' (λ x↦(z.pos x).1) z.du cw g.dW g.mono g.lower left right
end HG.FC
end
section
namespace HG.FC
open Real Set
private lemma mono {f d:ℝ→ℝ}{l r:ℝ}
  (df:∀x,HD f (d x) x)
  (hp:∀x∈Icc l r,0≤d x):MonotoneOn f (Icc l r):=by
 have cf:Cts f:=contIff.mpr λ x↦(df x).continuousAt
 exact monoOnD (f':=d)
  (cvxIcc l r) cf.continuousOn
  (λ x _↦(df x).hasDerivWithinAt) (λ x hx↦hp x (intSub hx))
lemma crest_bound {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (hh:0<h) (ha:h≤a) {l:ℝ}
  (hl:l≤0) (hlw:w l≤5/100) (hlr:v l-h*w l=0)
  (hr:∀t∈Icc l 0,0≤v t-h*w t)
  (bar:∀t∈Icc l 0,5/100≤w t→
   95/100*(w t-5/100)-274/1000*(w t-5/100)^2≤v t-h*w t):
  35/100≤u 0∧655/1000≤v 0-h*w 0∧
   ∃σ∈Icc l 0,w σ=1/10∧∀t∈Icc σ 0,
    w t∈Icc (1/10) 1∧68/100*(w t-5/100)≤v t-h*w t:=by
 let r:=λ t↦v t-h*w t
 let F:=λ t↦u t-(1-w t)*r t
 let J:=λ t↦w t-5/100
 let B:=λ t↦95/100*J t-274/1000*J t^2
 let G:=λ t↦F t-95/100*J t^2/2+274/1000*J t^3/3
 have hw:=mono z.dw hr
 have hzero:(0:ℝ)∈Icc l 0:=⟨hl,leR⟩
 have upper (x:ℝ) (hx:x∈Icc l 0):w x≤1:=
  (hw hx hzero hx.2).trans_eq z.w0
 have cw:Cts w:=contIff.mpr λ t↦(z.dw t).continuousAt
 obtain⟨b,hb,wb⟩:=ivtIcc hl cw.continuousOn
  (show(5:ℝ)/100∈Icc (w l) (w 0) from⟨hlw,by rw[z.w0]; norm_num⟩)
 have dr (x:ℝ):HD r (u x-(a+h)*r x-a*h*w x) x:=by
  apply((z.dv x).sub ((z.dw x).const_mul h)).congr_deriv
  unfold r
  ring
 let D:=λ x↦(1-w x)*((a+h)*r x+a*h*w x)
 have hd (x:ℝ) (hx:x∈Icc l 0):0≤D x:=by
  have pw:=(z.pos x).2.2
  have pr:0≤r x:=hr _ hx
  have pa:=hh.trans_le ha
  exact mulNN (subNN.mpr (upper x hx)) (by positivity)
 have dF (x:ℝ):HD F (r x^2+D x) x:=by
  apply((z.du x).sub (((z.dw x).const_sub 1).mul (dr x))).congr_deriv
  unfold D r
  ring
 have dG (x:ℝ):HD G (r x*(r x-B x)+D x) x:=by
  have dJ:HD J (r x) x:=(z.dw x).sub_const (5/100)
  apply(((dF x).sub (((dJ.pow 2).const_mul (95/100)).div_const 2)).add
   (((dJ.pow 3).const_mul (274/1000)).div_const 3)).congr_deriv
  unfold B
  ring
 have mF:=mono dF (λ x hx↦addNN (sqNN _) (hd x hx))
 have mG:MonotoneOn G (Icc b 0):=by
  apply mono dG
  intro x hx
  have hy:x∈Icc l 0:=⟨hb.1.trans hx.1,hx.2⟩
  have hx':5/100≤w x:=wb.ge.trans (hw hb hy hx.1)
  exact addNN (mulNN (hr x hy) (subNN.mpr (bar x hy hx'))) (hd x hy)
 have first:=mF (show l∈Icc l 0 from⟨leR,hl⟩) hb hb.1
 have second:=mG (show b∈Icc b 0 from⟨leR,hb.2⟩)
  (show(0:ℝ)∈Icc b 0 from⟨hb.2,leR⟩) hb.2
 have low:35/100≤u 0:=by
  dsimp only[G,J] at second
  unfold F at first second
  rw[show r l=0 from hlr,wb] at first
  rw[wb,z.w0] at second
  linarith only[first,second,(z.pos l).1]
 have rc:655/1000≤v 0-h*w 0:=by
  apply leT _ (bar 0 hzero (by rw[z.w0]; norm_num))
  rw[z.w0]
  norm_num
 obtain⟨σ,hσ,eσ⟩:=ivtIcc hl cw.continuousOn
  (show(1:ℝ)/10∈Icc (w l) (w 0) from⟨by linarith,by rw[z.w0]; norm_num⟩)
 refine⟨low,rc,σ,hσ,eσ,?_⟩
 intro x hx
 have hy:x∈Icc l 0:=⟨hσ.1.trans hx.1,hx.2⟩
 have he:1/10≤w x:=eσ.ge.trans (hw hσ hy hx.1)
 have hu:=upper x hy
 have hp:5/100≤w x:=by linarith only[he]
 refine⟨⟨he,hu⟩,leT ?_ (bar x hy hp)⟩
 have h':0≤95/100-274/1000*(w x-5/100)-68/100:=by linarith only[hu]
 linarith only[mulNN h' (subNN.mpr hp)]
end HG.FC
end
section
namespace HG
lemma step1 {e j r:ℝ}(he:0≤e) (he':e≤1/121)
  (hj:0≤j) (hj':j≤95/100)
  (hr:95/100*j-274/1000*j^2≤r):
  0≤r*(r-(95/100*j-274/1000*j^2))+e*(95/100-j)*(5/100+j-r/(95/100)):=by
 have hr0:0≤r:=by
  linarith only[hr,hj,mulLeR hj' hj]
 have hd:0≤e*(95/100-j):=mulNN he (subNN.mpr hj')
 by_cases h:0≤5/100+j-r/(95/100)
 ·exact addNN (mulNN hr0 (subNN.mpr hr)) (mulNN hd h)
 have high:e≤r-(95/100*j-274/1000*j^2):=by
  linarith only[h,he',sqNN j]
 linarith only[mulLeL high hr0,
  mulNN hd (show 0≤5/100+j by positivity),
  mulNN (mulNN he hj) hr0]
lemma step2 {d e j r u:ℝ}(hd:d≤2/11) (he:e≤1/121)
  (hj:0≤j) (hr:r=95/100*j-274/1000*j^2)
  (hu:0<u-(95/100-j)*r-e*(5/100)-d*(95/100*j-j^2/2)
   -(95/100*j^2/2-274/1000*j^3/3)-e*(j-j^2/(2*(95/100)))):
  0<u-d*r-e*(5/100+j)-(95/100-2*(274/1000)*j)*r:=by
 rw[hr] at hu⊢
 norm_num at hu⊢
 linarith only[hu,sqNN j,pow_nonneg hj 3,
  mulLeR hd (sqNN j),
  mulLeR he (sqNN j)]
end HG
end
section
namespace HG.FC
open Real Set Filter Topology
private lemma stay_above {f d:ℝ→ℝ}{p:ℝ}
  (df:∀x,HD f (d x) x) (pos:0<f p)
  (up:∀t∈Icc p 0,f t=0→(∀s∈Icc p t,0≤f s)→0<d t):
  ∀t∈Icc p 0,0<f t:=by
 intro y hy
 by_contra! bad
 have cf:Cts f:=contIff.mpr λ x↦(df x).continuousAt
 have hc:=(ccIcc (a:=p) (b:=(0:ℝ))).inter_right
  (closedLe cf (cConst (y:=(0:ℝ))))
 obtain⟨t,⟨ht,ht'⟩,hm⟩:=hc.exists_isMinOn ⟨y,hy,bad⟩ cId.continuousOn
 have first (s:ℝ) (hs:s∈Ico p t):0<f s:=by
  by_contra! neg
  exact hs.2.not_ge (minIff.mp hm s ⟨⟨hs.1,hs.2.le.trans ht.2⟩,neg⟩)
 have zero:f t=0:=by
  apply leAnti ht'
  by_contra! lt
  obtain⟨s,hs,eq⟩:=intermediate_value_Ico' ht.1 cf.continuousOn
   (show(0:ℝ)∈Ioc (f t) (f p) from⟨lt,pos.le⟩)
  exact(first s hs).ne' eq
 have pre (s:ℝ) (hs:s∈Icc p t):0≤f s:=by
  rcases hs.2.eq_or_lt with h|h
  ·exact(argEq f h |>.trans zero).ge
  exact(first s ⟨hs.1,h⟩).le
 have hpt:p<t:=ht.1.lt_of_ne λ h↦pos.ne' ((argEq f h).trans zero)
 have hd:=up t ht zero pre
 obtain⟨x,hx,hs⟩:=(((df t).tendsto_slope_zero_left.eventually (ltNhd hd)).and
  (evMem.mpr (Ioo_mem_nhdsLT (subN.mpr hpt)))).exists
 have hpos:=first (t+x) ⟨by linarith only[hs.1],add_lt_of_neg_right _ hs.2⟩
 simp only[smEq,zero,subZ] at hx
 exact hx.not_ge (mulNP (inv_nonpos.mpr hs.2.le) hpos.le)
private lemma enter {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (hh:0<h) (ha:h≤a) (hal:a≤1/11)
  {l p:ℝ}(hp:p∈Ioo l 0) (hlr:v l-h*w l=0)
  (hr:∀t∈Ioo l 0,0<v t-h*w t)
  (low:∀t∈Icc l p,w t≤5/100):
  0<u p-(1-w p)*(v p-h*w p)-a*h*w p:=by
 let r:=λ t↦v t-h*w t
 let X:=λ t↦u t-(1-w t)*r t-a*h*w t
 let DX:=λ t↦r t^2+((a+h)*(1-w t)-a*h)*r t+a*h*w t*(1-w t)
 have dr (t:ℝ):HD r (u t-(a+h)*r t-a*h*w t) t:=by
  apply((z.dv t).sub ((z.dw t).const_mul h)).congr_deriv
  unfold r
  ring
 have hrl:r l=0:=hlr
 have base:0≤X l:=by
  have hd:0≤u l-(a+h)*r l-a*h*w l:=by
   by_contra! lt
   obtain⟨x,hx,hs⟩:=(((dr l).tendsto_slope_zero_right.eventually (gtNhd lt)).and
    (evMem.mpr (Ioo_mem_nhdsGT (subP.mpr (hp.1.trans hp.2))))).exists
   have hpos:0< r (l+x):=hr _ ⟨by linarith only[hs.1],by linarith only[hs.2]⟩
   simp only[smEq,hrl,subZ] at hx
   exact hx.not_ge (mulNN (inv_nonneg.mpr hs.1.le) hpos.le)
  dsimp only[X]
  rw[hrl] at hd⊢
  linarith only[hd]
 have dX (t:ℝ):HD X (DX t) t:=by
  apply(((z.du t).sub (((z.dw t).const_sub 1).mul (dr t))).sub
   ((z.dw t).const_mul (a*h))).congr_deriv
  unfold DX r
  ring
 have st:SMOn X (Icc l p):=by
  have cx:=contIff.mpr λ t↦(dX t).continuousAt
  apply strictOnD (cvxIcc l p) cx.continuousOn
  intro t ht
  rw[intIcc] at ht
  rw[(dX t).deriv]
  have cl:=low t (ooInCc ht)
  have pw:=(z.pos t).2.2
  have pa:=hh.trans_le ha
  have pr:0< r t:=hr _ ⟨ht.1,ht.2.trans hp.2⟩
  have pw':0<1-w t:=by linarith only[cl]
  have hs:0<(a+h)*(1-w t)-a*h:=by
   linarith only[mulLeR cl (add_pos pa hh).le,
    mulLeR hal hh.le,pa,hh]
  exact add_pos (add_pos (powP pr 2) (mulP hs pr)) (by positivity)
 exact base.trans_lt (st ⟨leR,hp.1.le⟩ ⟨hp.1.le,leR⟩ hp.1)
lemma barrier_of_rise {a h T:ℝ}{u v w:Fn}(z:FC a h T u v w) (hh:0<h) (ha:h≤a) (hal:a≤1/11)
  {l:ℝ}(hl:l≤0) (hlw:w l<5/100) (hlr:v l-h*w l=0)
  (hr:∀t∈Ioo l 0,0<v t-h*w t):
  ∀t∈Icc l 0,5/100≤w t→
   95/100*(w t-5/100)-274/1000*(w t-5/100)^2≤v t-h*w t:=by
 have cw:Cts w:=contIff.mpr λ t↦(z.dw t).continuousAt
 have monoW:SMOn w (Icc l 0):=by
  apply strictOnD (cvxIcc l 0) cw.continuousOn
  intro t ht
  rw[intIcc] at ht
  rw[(z.dw t).deriv]
  exact hr t ht
 obtain⟨p,hp,hwp⟩:=intermediate_value_Ioo hl cw.continuousOn
  (show(5:ℝ)/100∈Ioo (w l) (w 0) from⟨hlw,by rw[z.w0]; norm_num⟩)
 have hp':=ooInCc hp
 have small (t:ℝ) (ht:t∈Icc l p):w t≤5/100:=
  (monoW.monotoneOn ⟨ht.1,ht.2.trans hp'.2⟩ hp' ht.2).trans_eq hwp
 have hbase:=z.enter hh ha hal hp hlr hr small
 let r:=λ t↦v t-h*w t
 let J:=λ t↦w t-5/100
 let W:=λ t↦95/100*J t-274/1000*J t^2
 let f:=λ t↦r t-W t
 let F:=λ t↦u t-(95/100-J t)*r t-a*h*(5/100)
  -(a+h)*(95/100*J t-J t^2/2)-(95/100*J t^2/2-274/1000*J t^3/3)
  -a*h*(J t-J t^2/(2*(95/100)))
 let D:=λ t↦r t*(r t-W t)+a*h*(95/100-J t)*(5/100+J t-r t/(95/100))
 have dr (t:ℝ):HD r (u t-(a+h)*r t-a*h*w t) t:=by
  apply((z.dv t).sub ((z.dw t).const_mul h)).congr_deriv
  unfold r
  ring
 have dJ (t:ℝ):HD J (r t) t:=(z.dw t).sub_const (5/100)
 have df (t:ℝ):HD f
   (u t-(a+h)*r t-a*h*(5/100+J t)-(95/100-2*(274/1000)*J t)*r t) t:=by
  apply((dr t).sub (((dJ t).const_mul (95/100)).sub
   (((dJ t).pow 2).const_mul (274/1000)))).congr_deriv
  unfold J
  ring
 have dF (t:ℝ):HD F (D t) t:=by
  have Q:=((dJ t).pow 2)
  have d₁:=((z.du t).sub (((dJ t).const_sub (95/100)).mul (dr t))).sub_const (a*h*(5/100))
  have d₂:=(((dJ t).const_mul (95/100)).sub (Q.div_const 2)).const_mul (a+h)
  have d₃:=((Q.const_mul (95/100)).div_const 2).sub
   ((((dJ t).pow 3).const_mul (274/1000)).div_const 3)
  have d₄:=((dJ t).sub (Q.div_const (2*(95/100)))).const_mul (a*h)
  apply(((d₁.sub d₂).sub d₃).sub d₄).congr_deriv
  unfold D W J
  ring
 have start:0<F p:=by
  dsimp only[F,J,r]
  rw[hwp] at hbase⊢
  linarith only[hbase]
 have pos:0<f p:=by
  dsimp only[f,W,J,r]
  have x:=hr p hp
  rw[hwp] at x⊢
  linarith only[x]
 have he:a*h≤1/121:=by
  have h':=mulLe hal (ha.trans hal) hh.le (by norm_num)
  linarith only[h']
 have bounds (t:ℝ) (ht:t∈Icc p 0):0≤J t∧J t≤95/100:=by
  have ht':t∈Icc l 0:=⟨hp'.1.trans ht.1,ht.2⟩
  have low:=monoW.monotoneOn hp' ht' ht.1
  have high:=monoW.monotoneOn ht' ⟨hl,leR⟩ ht.2
  unfold J
  constructor
  ·linarith only[hwp,low]
  linarith only[z.w0,high]
 have keep:∀t∈Icc p 0,0<f t:=by
  apply stay_above df pos
  intro t ht ht0 prev
  have hm:MonotoneOn F (Icc p t):=by
   apply monoOnD (cvxIcc p t)
    (λ s _↦(dF s).continuousAt.continuousWithinAt) (λ s _↦(dF s).hasDerivWithinAt)
   intro s hs
   have hy:s∈Icc p t:=intSub hs
   obtain⟨lo,hi⟩:=bounds s ⟨hy.1,hy.2.trans ht.2⟩
   exact step1 (mulNN (hh.trans_le ha).le hh.le) he lo hi (subNN.mp (prev s hy))
  have low:=start.trans_le (hm ⟨leR,ht.1⟩ ⟨ht.1,leR⟩ ht.1)
  exact step2 (by linarith only[ha,hal]) he (bounds t ht).1 (subEq.mp ht0) low
 intro t ht hwt
 have lo:p≤t:=by
  by_contra! neg
  exact(monoW ht hp' neg).not_ge (hwp.le.trans hwt)
 exact subNN.mp (keep t ⟨lo,ht.2⟩).le
end HG.FC
end
section
namespace RoundNine
open Function Filter Topology Widen Bridge Continuation
def Primitive {b:ℝ}{M R:Fn}(f:Physical.Fam b M R):Prop:=
 ∀s:ℝ,0<s→(∀t,f.X (0,t+s)=f.X (0,t)∧
  f.v (0,t+s)=f.v (0,t)∧f.a (0,t+s)=f.a (0,t))→f.T≤s
lemma sign {m b u:ℝ}(hb:0<b) (hb':b≤1/2) (hm:1<m)
  (upper:m≤11*(1-b)) (p:Physical.Raw b m u) (h:Phase.Two p.v p.T)
  (hrate:Per p.rate p.T):u<0:=by
 let w:=p.data.variation
 obtain⟨d,mid,⟨arc⟩⟩:=Phase.choose_phase (o:=p.data.orbit) h
 let o:=Phase.shift p.data.orbit d
 let z:=Phase.vary w d
 have motion:Motion o m:=λ t↦p.data.motion (t+d)
 have product:o.p=b*(1-b):=rfl
 have jet:PJet z:=Phase.jet p.data.jet d
 have lower:=slope_lower o (by linarith only[hb']:b<1) product
 have s1:=o.ordBar hb hb' product (posU o) lower motion
 have hhi:=o.upper_ratio hb hb' product (posU o) lower motion
 have s2:=Rise.bound z hb hb' product hm upper motion jet arc hhi s1
 have neg:=NewWeight.negative z hb hb' product hm upper motion jet arc s1 s2
 have eq:=(Phase.translate (z:=w) hrate d).trans p.data.multiplier
 exact eq▸neg
def cycles (b m ρ:ℝ):Prop:=
 ∃(c:Bsn.Cy m b) (T:ℝ),Sh.fund c T∧
  Nonempty (HG.Minors b T ρ c.x)
lemma ascent {a h T:ℝ}{u v w:Fn}
  (z:HG.FC a h T u v w)
  (hh:0<h) (ha:h≤a) (hal:a≤1/11):HG.Ascent h u v w:=by
 obtain⟨l,hl,hlw,hlr,hr,_⟩:=z.rise hh ha (z.depth hh ha hal)
 have bar:=z.barrier_of_rise hh ha hal hl hlw hlr hr
 have nc:∀t∈Set.Icc l 0,0≤v t-h*w t:=by
  intro t ht
  rcases ht.1.eq_or_lt with he|htl
  ·exact he▸hlr.ge
  rcases ht.2.eq_or_lt with he|htr
  ·subst t
   have hb:=bar 0 ht (by rw[z.w0]; norm_num)
   rw[z.w0] at hb⊢
   linarith only[hb]
  exact(hr t ⟨htl,htr⟩).le
 obtain⟨hc,hv,σ,hs,hσ,h⟩:=z.crest_bound hh ha hl hlw.le hlr nc bar
 rw[z.w0,mul_one] at hv
 exact⟨⟨l,hlw.le⟩,hc,hv,σ,hs.2,hσ,h⟩
lemma high {b:ℝ}(hb:0<b) (hb':b≤1/2)
  (m r:ℝ) (hm:11*(1-b)≤m) (h:cycles b m r):r<1:=by
 obtain⟨c,T,⟨pos,per,least⟩,⟨f⟩⟩:=h
 have hm1:1<m:=by linarith only[hb',hm]
 have hm0:0<m:=by linarith only[hm1]
 obtain⟨X,v,w,⟨g⟩,z,hx⟩:=f.fast hm1 hb (by linarith only[hb']) c.eqs pos per least
 have hh:=divP hb hm0
 have ha:=divLeR (show b≤1-b by linarith only[hb']) hm0.le
 have hal:(1-b)/m≤1/11:=(divLe hm0).mpr (by linarith only[hm])
 exact g.stable hb hb' hm hx z (ascent z hh ha hal)
end RoundNine
end
section
namespace Bsn
open Set Filter Function Topology Metric
open scoped NNReal
namespace Extension
def Segment {E:Type*}[NACG E] [NSp ℝ E]
  (F:ℝ→E→E) (p:E) (T:ℝ) (f:ℝ→E):Prop:=
 f 0=p∧∀t∈Icc 0 T,HD f (F t (f t)) t
def Regular {E:Type*}[NACG E] (F:ℝ→E→E):Prop:=
 Cts (uncurry F)∧∀T R:ℝ,∃K:ℝ≥0,
  ∀t∈Icc (-1) (T+1),LipschitzOnWith K (F t) (closedBall 0 R)
lemma step {E:Type*}[NACG E] [NSp ℝ E] [PrSp E]
  {F:ℝ→E→E}(reg:Regular F) (T R:ℝ):
  ∃δ:ℝ,0<δ∧∀s∈Icc 0 T,∀x:E,‖x‖≤R→
   ∃g:ℝ→E,g s=x∧∀t∈Icc s (s+δ),HD g (F t (g t)) t:=by
 let J:=Icc (-1:ℝ) (T+1)
 let D:=closedBall (0:E) (R+1)
 obtain⟨K,hK⟩:=reg.2 T (R+1)
 have compact:Cpct (J×ˢ D):=ccIcc.prod (isCompact_closedBall _ _)
 obtain⟨M,hM⟩:=compact.exists_bound_of_continuousOn reg.1.continuousOn
 let L:=Real.toNNReal M
 let δ:ℝ:=1/(2*(L+1))
 have pos:0<δ:=by unfold δ; positivity
 have size:2*δ≤1:=by
  unfold δ
  rw[←mulDivA,divLe (by positivity)]
  linarith only[L.coe_nonneg]
 refine⟨δ,pos,?_⟩
 intro s hs x hx
 let A:=Icc (s-2*δ) (s+2*δ)
 have subT:A⊆J:=by
  intro t ht
  exact⟨by linarith only[ht.1,hs.1,size],by linarith only[ht.2,hs.2,size]⟩
 have subD:closedBall x (↑(1:ℝ≥0):ℝ)⊆D:=by
  intro y hy
  rw[inCB,distZ]
  rw[inCB,NNReal.coe_one,dist_eq_norm] at hy
  linarith only[norm_le_norm_sub_add y x,hy,hx]
 let center:A:=⟨s,by constructor<;>linarith only[pos]⟩
 have pl:IsPicardLindelof F center x 1 0 L K:=by
  constructor
  ·exact λ t ht↦(hK t (subT ht)).mono subD
  ·intro z _
   exact(reg.1.comp (cId.prodMk (cConst (y:=z)))).continuousOn
  ·intro t ht z hz
   exact(hM (t,z) ⟨subT ht,subD hz⟩).trans (Real.le_coe_toNNReal _)
  ·change(L:ℝ)*max (s+2*δ-s) (s-(s-2*δ))≤_-_
   rw[add_sub_cancel_left,sub_sub_cancel,max_self,NNReal.coe_one,NNReal.coe_zero,subZ]
   unfold δ
   rw[←mulDivA,←mulDivA,divLe (by positivity)]
   linarith
 obtain⟨g,ig,dg⟩:=pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
 refine⟨g,ig,?_⟩
 intro t ht
 have h:t∈Ioo (s-2*δ) (s+2*δ):=
  ⟨by linarith only[pos,ht.1],by linarith only[pos,ht.2]⟩
 exact(dg t (ooInCc h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
lemma splice {E:Type*}[NACG E] [NSp ℝ E]
  {F:ℝ→E→E}{p:E}{s t:ℝ}{f g:ℝ→E}
  (hs:0≤s) (hf:Segment F p s f) (ig:g s=f s)
  (dg:∀u∈Icc s t,HD g (F u (g u)) u):
  ∃w,Segment F p t w:=by
 let w:=λ u:ℝ↦if u≤s then f u else g u
 have left (u:ℝ) (hu:u≤s):w u=f u:=if_pos hu
 have right (u:ℝ) (hu:s≤u):w u=g u:=by
  rcases hu.eq_or_lt with h|h
  ·subst u; exact(left s leR).trans ig.symm
  exact if_neg h.not_ge
 refine⟨w,(left 0 hs).trans hf.1,?_⟩
 intro u hu
 rcases ltTri u s with h|h|h
 ·rw[left u h.le]
  apply(hf.2 u ⟨hu.1,h.le⟩).congr_of_eventuallyEq
  exact(gtNhd h).mono λ v hv↦left v (le_of_lt hv)
 ·subst u
  have l:HasDerivWithinAt w (F s (w s)) (Iic s) s:=by
   rw[left s leR]
   exact(hf.2 s ⟨hs,leR⟩).hasDerivWithinAt.congr_of_mem left self_mem_Iic
  have r:HasDerivWithinAt w (F s (w s)) (Ici s) s:=by
   rw[right s leR]
   exact(dg s ⟨leR,hu.2⟩).hasDerivWithinAt.congr_of_mem right self_mem_Ici
  exact(l.union r).hasDerivAt (by simp)
 ·rw[right u h.le]
  apply(dg u ⟨h.le,hu.2⟩).congr_of_eventuallyEq
  exact(ltNhd h).mono λ v hv↦right v (le_of_lt hv)
def Bounded {E:Type*}[NACG E] [NSp ℝ E]
  (F:ℝ→E→E) (p:E):Prop:=
 ∀T:ℝ,0≤T→∃R:ℝ,∀t∈Icc 0 T,∀f,Segment F p t f→‖f t‖≤R
lemma finite {E:Type*}[NACG E] [NSp ℝ E] [PrSp E]
  {F:ℝ→E→E}{p:E}(reg:Regular F) (bound:Bounded F p)
  (T:ℝ) (hT:0≤T):∃f,Segment F p T f:=by
 obtain⟨R,hR⟩:=bound T hT
 obtain⟨δ,pos,next⟩:=step reg T (max R ‖p‖)
 have aux (n:ℕ):∀t∈Icc 0 T,t≤(n:ℝ)*δ→∃f,Segment F p t f:=by
  induction n with
  | zero=>
   intro t ht small
   simp only[Nat.cast_zero,zero_mul] at small
   obtain rfl:=leAnti small ht.1
   obtain⟨g,ig,dg⟩:=next 0 ht p (leMaxR _ _)
   exact⟨g,ig,λ u hu↦dg u ⟨hu.1,hu.2.trans (by linarith only[pos])⟩⟩
  | succ n ih=>
   intro t ht small
   rw[Nat.cast_succ,add_mul,oneM] at small
   let s:=max 0 (t-δ)
   have hs:s∈Icc 0 T:=
    ⟨leMaxL _ _,max_le hT (by linarith only[ht.2,pos])⟩
   obtain⟨f,hf⟩:=ih s hs (max_le (by positivity) (by linarith only[small]))
   obtain⟨g,ig,dg⟩:=next s hs (f s) ((hR s hs f hf).trans (leMaxL _ _))
   have le:t≤s+δ:=sub_le_iff_le_add.mp (leMaxR _ _)
   exact splice hs.1 hf ig λ u hu↦dg u ⟨hu.1,hu.2.trans le⟩
 obtain⟨n,hn⟩:=exists_nat_gt (T/δ)
 exact aux n T ⟨hT,leR⟩ ((divLt pos).mp hn).le
lemma agree {E:Type*}[NACG E] [NSp ℝ E]
  {F:ℝ→E→E}{p:E}{f g:ℝ→E}{s t u:ℝ}
  (reg:Regular F) (hf:Segment F p s f) (hg:Segment F p t g)
  (hu:0≤u) (hus:u≤s) (hut:u≤t):f u=g u:=by
 have cf:CtOn f (Icc 0 u):=
  λ v hv↦(hf.2 v ⟨hv.1,hv.2.trans hus⟩).continuousAt.continuousWithinAt
 have cg:CtOn g (Icc 0 u):=
  λ v hv↦(hg.2 v ⟨hv.1,hv.2.trans hut⟩).continuousAt.continuousWithinAt
 obtain⟨A,ha⟩:=ccIcc.exists_bound_of_continuousOn cf
 obtain⟨B,hb⟩:=ccIcc.exists_bound_of_continuousOn cg
 obtain⟨K,hK⟩:=reg.2 u (max A B)
 apply odeUnique (v:=F) (s:=λ _↦closedBall 0 (max A B))
  (K:=K) _ cf _ _ cg _ _ (hf.1.trans hg.1.symm) (show u∈Icc 0 u from⟨hu,leR⟩)
 ·exact λ v hv↦hK v ⟨by linarith only[hv.1],by linarith only[hv.2]⟩
 ·exact λ v hv↦(hf.2 v ⟨hv.1,hv.2.le.trans hus⟩).hasDerivWithinAt
 ·intro v hv
  rw[inCB,distZ]
  exact(ha v (coInCc hv)).trans (leMaxL _ _)
 ·exact λ v hv↦(hg.2 v ⟨hv.1,hv.2.le.trans hut⟩).hasDerivWithinAt
 ·intro v hv
  rw[inCB,distZ]
  exact(hb v (coInCc hv)).trans (leMaxR _ _)
lemma forward {E:Type*}[NACG E] [NSp ℝ E] [PrSp E]
  {F:ℝ→E→E}{p:E}(reg:Regular F) (bound:Bounded F p):
  ∃f:ℝ→E,f 0=p∧∀t:ℝ,0≤t→HD f (F t (f t)) t:=by
 let cap (t:ℝ):=max t 0+1
 have pos (t:ℝ):0≤cap t:=addNN (leMaxR _ _) zero_le_one
 choose g hg using λ t:ℝ↦finite reg bound (max t 0+1) (pos t)
 let f:=λ t↦g (max t 0) t
 refine⟨f,(hg (max 0 0)).1,?_⟩
 intro t ht
 have small:t<cap t:=(leMaxL _ _).trans_lt (lt_add_one _)
 have eq:f=ᶠ[𝓝 t] g t:=by
  rcases ht.eq_or_lt with h|h
  ·subst t
   filter_upwards[gtNhd small] with u hu
   by_cases h:0≤u
   ·have hs:u≤cap (max u 0):=by simp[cap,max_eq_left h]
    exact agree (f:=g (max u 0)) reg (hg (max u 0)) (hg 0) h hs hu.le
   simp[f,max_eq_right (le_of_not_ge h)]
  filter_upwards[gtNhd small,ltNhd h] with u hu h0
  have hs:u≤cap (max u 0):=by simp[cap,max_eq_left h0.le]
  exact agree (f:=g (max u 0)) reg (hg (max u 0)) (hg t) h0.le hs hu.le
 rw[eq.eq_of_nhds]
 exact(hg t).2 t ⟨ht,small.le⟩ |>.congr_of_eventuallyEq eq
lemma linear {E:Type*}[NACG E] [NSp ℝ E] [PrSp E]
  {F:ℝ→E→E}(cont:Cts (uncurry F)) (zero:∀t,F t 0=0)
  (lip:∀T:ℝ,∃K:ℝ≥0,∀t∈Icc (-1) (T+1),LipschitzWith K (F t)) (p:E):
  ∃f:ℝ→E,f 0=p∧∀t:ℝ,0≤t→HD f (F t (f t)) t:=by
 have reg:Regular F:=by
  refine⟨cont,?_⟩
  intro T _
  obtain⟨K,hK⟩:=lip T
  exact⟨K,λ t ht↦(hK t ht).lipschitzOnWith⟩
 apply forward reg
 intro T _
 obtain⟨K,hK⟩:=lip T
 refine⟨‖p‖*Real.exp (K*T),?_⟩
 intro t ht f hf
 have df (u:ℝ) (hu:u∈Ico 0 t):=hf.2 u (coInCc hu)
 have le (u:ℝ) (hu:u∈Ico 0 t):‖F u (f u)‖≤K*‖f u‖+0:=by
  have hu':u∈Icc (-1:ℝ) (T+1):=
   ⟨by linarith only[hu.1],by linarith only[hu.2,ht.2]⟩
  simpa only[zero,distZ,addZ] using(hK u hu').dist_le_mul (f u) 0
 have b:=norm_le_gronwallBound_of_norm_deriv_right_le (f':=λ u↦F u (f u))
  (HasDerivAt.continuousOn hf.2) (λ u hu↦(df u hu).hasDerivWithinAt)
  (le_of_eq (argEq norm hf.1)) le t ⟨ht.1,leR⟩
 rw[gronwallBound_ε0,subZ] at b
 exact b.trans (mulLeL
  (expLe.mpr (mulLeL ht.2 K.coe_nonneg)) (norm_nonneg _))
end Extension
end Bsn
end
section
namespace Bsn
open Function Filter Topology Set
open scoped NNReal
def minor (b X:ℝ) (v:St):St:=
 (v.2.1-b*v.1,v.2.2-(1-b)*v.2.1,b*(1-b)*X*v.1-v.2.2)
def minorOp (b X:ℝ):St→L[ℝ] St:=
 LinearMap.toContinuousLinearMap {
  toFun:=minor b X
  map_add':=by
   intro u v
   ext<;>simp[minor]<;>ring
  map_smul':=by
   intro r v
   ext<;>simp[minor]<;>ring}
lemma minorC (b:ℝ) {X:ℝ→ℝ}(hc:Cts X):
  Cts (λ t↦minorOp b (X t)):=by
 apply continuous_clm_apply.mpr
 intro v
 change Cts (λ t↦minor b (X t) v)
 unfold minor
 fun_prop
namespace LinT
lemma bound {E:Type*}[NACG E] [NSp ℝ E]
  {A:ℝ→E→L[ℝ] E}(hc:Cts A) (a b:ℝ):
  ∃K:ℝ≥0,∀t∈Icc a b,LipschitzWith K (A t):=by
 obtain⟨C,hC⟩:=ccIcc.exists_bound_of_continuousOn
  (s:=Icc a b) hc.continuousOn
 exact⟨C.toNNReal,λ t ht↦ContinuousLinearMap.lipschitzWith_of_opNorm_le
  ((hC t ht).trans (Real.le_coe_toNNReal _))⟩
lemma agree {E:Type*}[NACG E] [NSp ℝ E]
  {A:ℝ→E→L[ℝ] E}(hc:Cts A) {f g:ℝ→E}{a b:ℝ}
  (h:0∈Ioo a b)
  (df:∀t∈Ioo a b,HD f (A t (f t)) t)
  (dg:∀t∈Ioo a b,HD g (A t (g t)) t) (he:f 0=g 0):
  EqOn f g (Ioo a b):=by
 obtain⟨K,hK⟩:=bound hc a b
 exact ODE_solution_unique_of_mem_Ioo (v:=λ t↦A t) (s:=λ _↦univ)
  (λ t ht↦(hK t (ooInCc ht)).lipschitzOnWith) h
  (λ t ht↦⟨df t ht,trivial⟩) (λ t ht↦⟨dg t ht,trivial⟩) he
lemma unique {E:Type*}[NACG E] [NSp ℝ E]
  {A:ℝ→E→L[ℝ] E}(hc:Cts A) {f g:ℝ→E}
  (df:∀t,HD f (A t (f t)) t)
  (dg:∀t,HD g (A t (g t)) t) (he:f 0=g 0):f=g:=by
 funext t
 exact agree hc (a:=-(|t|+1)) (b:=|t|+1)
  ⟨by linarith[absNN t],by linarith[absNN t]⟩
  (λ s _↦df s) (λ s _↦dg s) he
  ⟨by linarith[neg_le_abs t],by linarith[le_abs_self t]⟩
end LinT
lemma minor_unique {b:ℝ}{X:ℝ→ℝ}(hc:Cts X) {f g:ℝ→St}
  (df:∀t,HD f (minor b (X t) (f t)) t)
  (dg:∀t,HD g (minor b (X t) (g t)) t) (he:f 0=g 0):f=g:=
 LinT.unique (minorC b hc) df dg he
lemma minor_eqOn {b:ℝ}{X:ℝ→ℝ}(hc:Cts X) {f g:ℝ→St}{T:ℝ}
  (df:∀t∈Icc 0 T,HD f (minor b (X t) (f t)) t)
  (dg:∀t∈Icc 0 T,HD g (minor b (X t) (g t)) t) (he:f 0=g 0):
  EqOn f g (Icc 0 T):=by
 obtain⟨K,hK⟩:=LinT.bound (minorC b hc) 0 T
 exact odeUnique (v:=λ t↦minor b (X t))
  (s:=λ _↦univ) (K:=K) (λ t ht↦(hK t (coInCc ht)).lipschitzOnWith)
  (λ t ht↦(df t ht).continuousAt.continuousWithinAt)
  (λ t ht↦(df t (coInCc ht)).hasDerivWithinAt) (λ _ _↦trivial)
  (λ t ht↦(dg t ht).continuousAt.continuousWithinAt)
  (λ t ht↦(dg t (coInCc ht)).hasDerivWithinAt) (λ _ _↦trivial) he
namespace LinT
lemma one_side {E:Type*}[NACG E] [NSp ℝ E] [PrSp E]
  {A:ℝ→E→L[ℝ] E}(hc:Cts A) (p:E):
  ∃f:ℝ→E,f 0=p∧∀t:ℝ,0≤t→HD f (A t (f t)) t:=by
 apply Extension.linear (F:=λ t↦A t) _ (λ _↦map_zero _) (λ T↦bound hc _ _) p
 exact(hc.comp cFst).clm_apply cSnd
lemma solve {E:Type*}[NACG E] [NSp ℝ E] [PrSp E]
  {A:ℝ→E→L[ℝ] E}(hc:Cts A) (p:E):
  ∃f:ℝ→E,(∀t,HD f (A t (f t)) t)∧f 0=p:=by
 obtain⟨f,fi,df⟩:=one_side hc p
 obtain⟨g,gi,dg⟩:=one_side (A:=λ t↦-A (-t)) (hc.comp continuous_neg).neg p
 let u:=λ t:ℝ↦g (-t)
 have du (t:ℝ) (ht:t≤0):HD u (A t (u t)) t:=by
  simpa only[u,neg_neg,neg_apply,neg_one_smul,Function.comp_def]
   using(dg (-t) (neg_nonneg.mpr ht)).scomp t (hasDerivAt_neg t)
 let w:=λ t:ℝ↦if t≤0 then u t else f t
 have left (t:ℝ) (ht:t≤0):w t=u t:=if_pos ht
 have right (t:ℝ) (ht:0≤t):w t=f t:=by
  rcases ht.eq_or_lt with e|h
  ·subst t
   simp[w,u,gi,fi]
  exact if_neg h.not_ge
 refine⟨w,?_,(right 0 leR).trans fi⟩
 intro t
 rcases ltTri t 0 with h|h|h
 ·rw[left t h.le]
  exact(du t h.le).congr_of_eventuallyEq ((gtNhd h).mono λ s hs↦left s (le_of_lt hs))
 ·subst t
  have l:HasDerivWithinAt w (A 0 (w 0)) (Iic 0) 0:=by
   rw[left 0 leR]
   exact(du 0 leR).hasDerivWithinAt.congr_of_mem left self_mem_Iic
  have r:HasDerivWithinAt w (A 0 (w 0)) (Ici 0) 0:=by
   rw[right 0 leR]
   exact(df 0 leR).hasDerivWithinAt.congr_of_mem right self_mem_Ici
  exact(l.union r).hasDerivAt (by simp)
 ·rw[right t h.le]
  exact(df t h.le).congr_of_eventuallyEq ((ltNhd h).mono λ s hs↦right s (le_of_lt hs))
end LinT
lemma minorEx (b:ℝ) {X:ℝ→ℝ}(hc:Cts X) (w:St):
  ∃f:ℝ→St,(∀t,HD f (minor b (X t) (f t)) t)∧f 0=w:=
 LinT.solve (minorC b hc) w
lemma minor_forward (b:ℝ) (X:ℝ→ℝ) (hc:CtOn X (Ici 0)) (w:St):
  ∃f:ℝ→St,(∀t,0≤t→HD f (minor b (X t) (f t)) t)∧f 0=w:=by
 have h:Cts (λ t:ℝ↦X (max t 0)):=
  hc.comp_continuous (cId.max cConst) (λ t↦leMaxR t 0)
 obtain⟨f,df,e⟩:=minorEx b h w
 refine⟨f,λ t ht↦?_,e⟩
 simpa only[max_eq_left ht] using df t
end Bsn
end
section
namespace FloqP
open Function Filter Set Topology Bsn
private lemma driven {y g:Fn}{b T:ℝ}(hT:0<T) (h₀:0≤y 0)
  (d:∀t,0≤t→HD y (g t-b*y t) t)
  (hg:∀t∈Ioo (0:ℝ) T,0<g t):0<y T:=by
 let w:=λ t↦Real.exp (b*t)*y t
 have dw (t:ℝ) (ht:0≤t):HD w (Real.exp (b*t)*g t) t:=by
  apply(((dId t).const_mul b).exp.mul (d t ht)).congr_deriv
  ring
 have mono:SMOn w (Icc 0 T):=by
  apply strictOnD (cvxIcc _ _)
   (λ t ht↦(dw t ht.1).continuousAt.continuousWithinAt)
  intro t h
  rw[intIcc] at h
  rw[(dw _ h.1.le).deriv]
  exact mulP (expP _) (hg t h)
 have hw:0≤w 0:=mulNN (expP _).le h₀
 exact posMulR (hw.trans_lt
  (mono (leftIcc.mpr hT.le) (rightIcc.mpr hT.le) hT)) (expP _).le
private lemma first_segment {y:Fn}(hy:CtAt y 0) (hp:0<y 0):
  ∃δ:ℝ,0<δ∧∀t∈Ioo 0 δ,0<y t:=by
 obtain⟨l,u,h,hl⟩:=mem_nhds_iff_exists_Ioo_subset.mp
  (hy.preimage_mem_nhds (Ioi_mem_nhds hp))
 exact⟨u,h.2,λ t ht↦hl ⟨h.1.trans ht.1,ht.2⟩⟩
lemma positive {b:ℝ}{X:Fn}(hb:0<b) (hb':b<1) (hx:∀t,0<X t)
  (f:ℝ→St) (df:∀t,0≤t→HD f (minor b (X t) (f t)) t)
  (h0:0≤f 0) (hn:f 0≠0) (t:ℝ) (ht:0<t):
  0<(f t).1∧0<(f t).2.1∧0<(f t).2.2:=by
 let x:Fn:=λ u↦(f u).1
 let n:Fn:=λ u↦(f u).2.1
 let r:Fn:=λ u↦(f u).2.2
 have dx (u:ℝ) (hu:0≤u):HD x (n u-b*x u) u:=by
  apply(df u hu).hasFDerivAt.fst.hasDerivAt.congr_deriv
  simp[minor,x,n]
 have dn (u:ℝ) (hu:0≤u):HD n (r u-(1-b)*n u) u:=by
  apply(df u hu).hasFDerivAt.snd.fst.hasDerivAt.congr_deriv
  simp[minor,n,r]
 have dr (u:ℝ) (hu:0≤u):HD r (b*(1-b)*X u*x u-1*r u) u:=by
  apply(df u hu).hasFDerivAt.snd.snd.hasDerivAt.congr_deriv
  simp[minor,r,x]
 change 0≤x 0∧0≤n 0∧0≤r 0 at h0
 let good (g:Fn) (s:ℝ):=∀u∈Ioo (0:ℝ) s,0<g u
 have toX (s:ℝ) (hs:0<s) (h:good n s):0<x s:=
  driven hs h0.1 dx h
 have toN (s:ℝ) (hs:0<s) (h:good r s):0<n s:=
  driven hs h0.2.1 dn h
 have toR (s:ℝ) (hs:0<s) (h:good x s):0< r s:=
  driven (g:=λ u↦b*(1-b)*X u*x u) hs h0.2.2 dr
   (λ u hu↦mulP (mulP (mulP hb (subP.mpr hb')) (hx u)) (h u hu))
 have propagate {a c:Fn}
   (h:∀s,0<s→good a s→0<c s) {s:ℝ}(ha:good a s):good c s:=
  λ u hu↦h u hu.1 (λ z hz↦ha z ⟨hz.1,hz.2.trans hu.2⟩)
 have start:∃δ:ℝ,0<δ∧good x δ:=by
  rcases h0.1.eq_or_lt with ex|px
  ·rcases h0.2.1.eq_or_lt with en|pn
   ·rcases h0.2.2.eq_or_lt with er|pr
    ·exact(hn (Prod.ext ex.symm (Prod.ext en.symm er.symm))).elim
    obtain⟨δ,hδ,p⟩:=first_segment (dr 0 leR).continuousAt pr
    exact⟨δ,hδ,propagate toX (propagate toN p)⟩
   obtain⟨δ,hδ,p⟩:=first_segment (dn 0 leR).continuousAt pn
   exact⟨δ,hδ,propagate toX p⟩
  exact first_segment (dx 0 leR).continuousAt px
 obtain⟨δ,hδ,p⟩:=start
 have allX:good x t:=by
  intro u hu
  by_contra! hbad
  have le:δ≤u:=leNot λ h↦hbad.not_gt (p u ⟨hu.1,h⟩)
  let B:=Icc δ u ∩ x ⁻¹' Iic 0
  have cx:CtOn x (Icc δ u):=
   λ z hz↦(dx z (hδ.le.trans hz.1)).continuousAt.continuousWithinAt
  have hB:Cpct B:=ccIcc.of_isClosed_subset
   (cx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain⟨s,⟨hs,hs'⟩,hmin⟩:=hB.exists_isMinOn
   ⟨u,⟨le,leR⟩,hbad⟩ cOnId
  have prev:good x s:=by
   intro z hz
   rcases lt_or_ge z δ with h|h
   ·exact p z ⟨hz.1,h⟩
   by_contra! hne
   exact hz.2.not_ge (minIff.mp hmin z ⟨⟨h,hz.2.le.trans hs.2⟩,hne⟩)
  exact(show x s≤0 from hs').not_gt
   (toX s (hδ.trans_le hs.1) (propagate toN (propagate toR prev)))
 have allR:=propagate toR allX
 exact⟨toX t ht (propagate toN allR),toN t ht allR,toR t ht allX⟩
private def agg (r S:ℝ) (f:ℝ→St):ℕ→ℝ→St
 | 0=>λ _↦0
 | k+1=>λ t↦f t+r⁻¹•agg r S f k (t+S)
private lemma append_last (r S:ℝ) (f:ℝ→St) (k:ℕ) (t:ℝ):
  agg r S f (k+1) t=agg r S f k t+(r⁻¹)^k•f (t+k*S):=by
 induction k generalizing t with
 | zero=>simp[agg]
 | succ k ih=>
  change f t+r⁻¹•agg r S f (k+1) (t+S)=_
  rw[ih (t+S),smul_add,←mul_smul,←add_assoc,
   pow_succ',Nat.cast_succ,add_mul,oneM,
   show t+S+k*S=t+(k*S+S) by ring]
  rfl
private lemma fold_period {r S:ℝ}{f:ℝ→St}{k:ℕ}(hr:0< r)
  (jump:∀t,f (t+k*S)=r^k•f t) (t:ℝ):
  agg r S f k (t+S)=r•agg r S f k t:=by
 have eq:=append_last r S f k t
 rw[agg,jump,inv_pow,inv_smul_smul₀ (pow_ne_zero _ hr.ne'),
  add_comm _ (f t)] at eq
 have h:=argEq (λ y:St↦r•y) (add_left_cancel eq)
 simpa only[smul_inv_smul₀ hr.ne'] using h
private lemma fold_deriv {r S b:ℝ}{X:Fn}{f:ℝ→St}(p:Per X S)
  (df:∀t,HD f (minor b (X t) (f t)) t) (k:ℕ) (t:ℝ):
  HD (agg r S f k) (minor b (X t) (agg r S f k t)) t:=by
 induction k generalizing t with
 | zero=>
  exact(dConst t (0:St)).congr_deriv (map_zero (minorOp b (X t))).symm
 | succ k ih=>
  apply((df t).add (((ih (t+S)).comp_add_const t S).const_smul r⁻¹)).congr_deriv
  rw[p t]
  exact((map_add (minorOp b (X t)) (f t) (r⁻¹•agg r S f k (t+S))).trans
   (argEq ((minorOp b (X t) (f t))+·)
    (mapSm (minorOp b (X t)) r⁻¹ (agg r S f k (t+S))))).symm
private lemma fold_pos {r S:ℝ}{f:ℝ→St}(hr:0< r)
  (pos:∀t,0<(f t).1∧0<(f t).2.1∧0<(f t).2.2)
  (k:ℕ) (hk:0<k) (t:ℝ):
  0<(agg r S f k t).1∧0≤(agg r S f k t).2.1∧
   0≤(agg r S f k t).2.2:=by
 have nonneg (i:ℕ) (u:ℝ):0≤agg r S f i u:=by
  induction i generalizing u with
  | zero=>exact leR
  | succ i ih=>
   obtain⟨hx,hn,hy⟩:=pos u
   have h:=ih (u+S)
   have hi:=(inv_pos.mpr hr).le
   exact⟨addNN hx.le (mulNN hi h.1),addNN hn.le (mulNN hi h.2.1),
    addNN hy.le (mulNN hi h.2.2)⟩
 have h:=nonneg k t
 refine⟨?_,h.2.1,h.2.2⟩
 cases k with
 | zero=>exact(Nat.lt_irrefl _ hk).elim
 | succ j=>
  exact addPN (pos t).1
   (mulNN (inv_pos.mpr hr).le (nonneg j (t+S)).1)
lemma descend {r S b:ℝ}{X:Fn}{f:ℝ→St}{k:ℕ}(hr:0< r)
  (hk:0<k) (p:Per X S) (df:∀t,HD f (minor b (X t) (f t)) t)
  (pos:∀t,0<(f t).1∧0<(f t).2.1∧0<(f t).2.2)
  (jump:∀t,f (t+k*S)=r^k•f t):Nonempty (HG.Minors b S r X):=by
 let g:=agg r S f k
 refine⟨⟨λ t↦(g t).1,λ t↦(g t).2.1,λ t↦(g t).2.2,
  fold_pos hr pos k hk,?_,?_⟩⟩
 ·intro t
  have dg:HD g (minor b (X t) (g t)) t:=fold_deriv p df k t
  have d:=dg.hasFDerivAt
  refine⟨d.fst.hasDerivAt.congr_deriv ?_,d.snd.fst.hasDerivAt.congr_deriv ?_,
   d.snd.snd.hasDerivAt.congr_deriv ?_⟩<;>simp[minor]
 intro t
 have h:g (t+S)=r•g t:=fold_period hr jump t
 rw[h]
 exact⟨rfl,rfl,rfl⟩
lemma extend {b T ρ:ℝ}{X:Fn}(hb:0<b) (hb':b<1) (hx:∀t,0<X t)
  (hc:Cts X) (hT:0<T) (p:Per X T) (hr:0<ρ) (f:ℝ→St)
  (df:∀t,HD f (minor b (X t) (f t)) t)
  (h0:0≤f 0) (hn:f 0≠0) (he:f T=ρ•f 0):
  (∀t,0<(f t).1∧0<(f t).2.1∧0<(f t).2.2)∧
   ∀t,f (t+T)=ρ•f t:=by
 have shift:(λ t↦f (t+T))=λ t↦ρ•f t:=by
  apply minor_unique (b:=b) hc
  ·intro t
   rw[←p t]
   exact(df (t+T)).comp_add_const t T
  ·intro t
   exact((df t).const_smul ρ).congr_deriv (mapSm (minorOp b (X t)) ρ (f t)).symm
  simpa only[zeroAdd] using he
 have jump (t:ℝ) (n:ℕ):f (t+n*T)=ρ^n•f t:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[Nat.cast_succ,add_mul,oneM,←add_assoc,congrFun shift (t+n*T),ih,
    pow_succ',mul_smul]
 refine⟨?_,λ t↦congrFun shift t⟩
 intro t
 obtain⟨n,hn'⟩:=exists_nat_gt (-t/T)
 have ht:0<t+n*T:=by linarith only[(divLt hT).mp hn']
 have h:=positive hb hb' hx f (λ u _↦df u) h0 hn _ ht
 rw[jump] at h
 have hp:=(powP hr n).le
 exact⟨posMulR h.1 hp,posMulR h.2.1 hp,
  posMulR h.2.2 hp⟩
lemma lift {b T ρ:ℝ}{X:Fn}(hb:0<b) (hb':b<1) (hx:∀t,0<X t)
  (hc:Cts X) (hT:0<T) (p:Per X T) (hr:0<ρ) (f:ℝ→St)
  (df:∀t,HD f (minor b (X t) (f t)) t)
  (h0:0≤f 0) (hn:f 0≠0) (he:f T=ρ•f 0):
  Nonempty (HG.Minors b T ρ X):=by
 obtain⟨pos,jump⟩:=extend hb hb' hx hc hT p hr f df h0 hn he
 apply descend hr (k:=1) one_pos p df pos
 intro t
 simpa only[Nat.cast_one,oneM,pow_one] using jump t
lemma read {m b T ρ:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:Cy m b) (hT:0<T)
  (hp:∀t,c.x (t+T)=c.x t∧c.v (t+T)=c.v t∧c.a (t+T)=c.a t)
  (hr:1≤ρ) (f:ℝ→St)
  (df:∀t,0≤t→HD f (minor b (c.x t) (f t)) t)
  (h0:0≤f 0) (hn:f 0≠0) (he:f T=ρ•f 0):
  ∃r,RoundNine.cycles b m r∧1≤r:=by
 have hc:Cts c.x:=
  contIff.mpr λ t↦(c.eqs.2.1 t).1.continuousAt
 obtain⟨g,dg,hg⟩:=minorEx b hc (f 0)
 have hT':g T=f T:=
  minor_eqOn hc (T:=T) (λ t _↦dg t) (λ t ht↦df t ht.1)
   hg (rightIcc.mpr hT.le)
 have hr':=zeroLt.trans_le hr
 obtain⟨pos,jump⟩:=extend hb hb' (λ t↦(c.eqs.1 t).1) hc hT (λ t↦(hp t).1) hr'
  g dg (by rw[hg]; exact h0) (by rw[hg]; exact hn) (by rw[hT',hg,he])
 obtain⟨S,hS,pS,lS⟩:=Cone.exists_least hm hb hb' c.eqs
 obtain⟨k,hk,hkT⟩:=Cone.multiple hS pS lS hT hp
 let r:=ρ^(k:ℝ)⁻¹
 have hrk:r^k=ρ:=Real.rpow_inv_natCast_pow hr'.le hk.ne'
 have hr1:1≤r:=Real.one_le_rpow hr (by positivity)
 refine⟨r,⟨c,S,⟨hS,pS,lS⟩,?_⟩,hr1⟩
 apply descend (zeroLt.trans_le hr1) hk (λ t↦(pS t).1) dg pos
 intro t
 rw[hkT,hrk,jump]
end FloqP
end
section
namespace Bsn.Perron
open Set
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/mo-453111.lean#L88-L275 (via LTS Wiki)
def Pos (v:St):Prop:=0<v.1∧0<v.2.1∧0<v.2.2
def Strong (A:St→ₗ[ℝ] St):Prop:=
 ∀v:St,0≤v→v≠0→Pos (A v)
lemma Pos.nonneg {v:St}(h:Pos v):0≤v:=
 ⟨h.1.le,h.2.1.le,h.2.2.le⟩
lemma Pos.ne_zero {v:St}(h:Pos v):v≠0:=by
 intro hv
 subst v
 exact(lt_irrefl (0:ℝ)) h.1
lemma nonnegative_diff {v w:St}(h:v≤w):0≤w-v:=
 ⟨subNN.mpr h.1,subNN.mpr h.2.1,subNN.mpr h.2.2⟩
lemma Pos.smul {v:St}(h:Pos v) {r:ℝ}(hr:0< r):Pos (r•v):=
 ⟨mulP hr h.1,mulP hr h.2.1,mulP hr h.2.2⟩
def mass (v:St):ℝ:=v.1+v.2.1+v.2.2
lemma mass_smul (r:ℝ) (v:St):mass (r•v)=r*mass v:=by
 change r*v.1+r*v.2.1+r*v.2.2=r*(v.1+v.2.1+v.2.2)
 ring
lemma mass_mono {v w:St}(h:v≤w):mass v≤mass w:=
 addLe (addLe h.1 h.2.1) h.2.2
lemma Pos.mass_pos {v:St}(h:Pos v):0<mass v:=
 add_pos (add_pos h.1 h.2.1) h.2.2
def simplex:Set St:={v | 0≤v∧mass v=1}
lemma simplex_nonempty:simplex.Nonempty:=by
 refine⟨(1,0,0),⟨zero_le_one,leR,leR⟩,?_⟩
 norm_num[mass]
lemma simplex_ne {v:St}(h:v∈simplex):v≠0:=by
 intro hv
 subst v
 have hm:mass 0=1:=h.2
 norm_num[mass] at hm
lemma simplex_compact:Cpct simplex:=by
 have hc:Cts mass:=by unfold mass; fun_prop
 have hcl:IsClosed simplex:=
  (isClosed_Ici (a:=(0:St))).inter (isClosed_eq hc cConst)
 refine(ccIcc (a:=(0:St)) (b:=(1,1,1))).of_isClosed_subset hcl ?_
 intro v hv
 have h₁:0≤v.1∧0≤v.2.1∧0≤v.2.2:=hv.1
 have h₂:v.1+v.2.1+v.2.2=1:=hv.2
 refine⟨hv.1,?_,?_,?_⟩
 ·change v.1≤1
  linarith only[h₁.2.1,h₁.2.2,h₂]
 ·change v.2.1≤1
  linarith only[h₁.1,h₁.2.2,h₂]
 ·change v.2.2≤1
  linarith only[h₁.1,h₁.2.1,h₂]
def bound (v w:St):ℝ:=min (w.1/v.1) (min (w.2.1/v.2.1) (w.2.2/v.2.2))
lemma bound_le {v:St}(h:Pos v) (w:St):bound v w•v≤w:=by
 have hl:bound v w≤min (w.2.1/v.2.1) (w.2.2/v.2.2):=minLeR _ _
 exact⟨(leDiv h.1).mp (min_le_left _ _),
  (leDiv h.2.1).mp (hl.trans (min_le_left _ _)),
  (leDiv h.2.2).mp (hl.trans (minLeR _ _))⟩
lemma lt_bound {v w:St}{r:ℝ}(h:Pos v) (hp:Pos (w-r•v)):
  r<bound v w:=
 lt_min ((ltDiv h.1).mpr (subP.mp hp.1))
  (lt_min ((ltDiv h.2.1).mpr (subP.mp hp.2.1))
   ((ltDiv h.2.2).mpr (subP.mp hp.2.2)))
lemma optimize {A:St→ₗ[ℝ] St}(h:Strong A):
  ∃(r:ℝ) (v:St),0≤r∧v∈simplex∧r•v≤A v∧
   ∀(s:ℝ) (w:St),0≤s→w∈simplex→s•w≤A w→s≤r:=by
 have hc:=A.continuous_of_finiteDimensional
 have hmass:Cts mass:=by unfold mass; fun_prop
 obtain⟨u,_,hu⟩:=simplex_compact.exists_isMaxOn simplex_nonempty (hmass.comp hc).continuousOn
 let K:={p:ℝ×St | 0≤p.1∧p.2∈simplex∧p.1•p.2≤A p.2}
 have hK:Cpct K:=by
  have hcl:IsClosed K:=
   (isClosed_Ici.preimage cFst).inter
   ((simplex_compact.isClosed.preimage cSnd).inter
    (closedLe (cFst.smul cSnd) (hc.comp cSnd)))
  refine((ccIcc (a:=0) (b:=mass (A u))).prod simplex_compact).of_isClosed_subset hcl ?_
  intro p hp
  have hle:=mass_mono hp.2.2
  rw[mass_smul,hp.2.1.2,mul_one] at hle
  exact⟨⟨hp.1,hle.trans (hu hp.2.1)⟩,hp.2.1⟩
 obtain⟨w,hw⟩:=simplex_nonempty
 have h0:K.Nonempty:=by
  refine⟨(0,w),leR,hw,?_⟩
  change(0:ℝ)•w≤A w
  rw[zero_smul]
  exact(h w hw.1 (simplex_ne hw)).nonneg
 obtain⟨p,hp,hmax⟩:=hK.exists_isMaxOn h0 cFst.continuousOn
 exact⟨p.1,p.2,hp.1,hp.2.1,hp.2.2,λ s z hs hz hle↦
  hmax (show(s,z)∈K from⟨hs,hz,hle⟩)⟩
lemma normEig {A:St→ₗ[ℝ] St}(h:Strong A):
  ∃(r:ℝ) (v:St),0< r∧Pos v∧mass v=1∧A v=r•v:=by
 obtain⟨r,v,hr,hv,hle,hmax⟩:=optimize h
 have ha:=h v hv.1 (simplex_ne hv)
 have he:A v=r•v:=by
  by_contra ne
  have hi:=h (A v-r•v) (nonnegative_diff hle) (sub_ne_zero.mpr ne)
  rw[map_sub,mapSm] at hi
  have hlt:=lt_bound ha hi
  let t:=(mass (A v))⁻¹
  have ht:0<t:=inv_pos.mpr ha.mass_pos
  have hw:t•A v∈simplex:=by
   refine⟨(ha.smul ht).nonneg,?_⟩
   rw[mass_smul]
   exact inv_mul_cancel₀ ha.mass_pos.ne'
  apply hlt.not_ge
  apply hmax _ _ (hr.trans hlt.le) hw
  rw[mapSm,smul_comm (bound (A v) (A (A v))) t]
  exact smul_le_smul_of_nonneg_left (bound_le ha _) ht.le
 have hp:0< r:=by
  have hpos:=ha.mass_pos
  rwa[he,mass_smul,hv.2,mul_one] at hpos
 refine⟨r,v,hp,?_,hv.2,he⟩
 have hh:=ha.smul (inv_pos.mpr hp)
 rwa[he,smul_smul,inv_mul_cancel₀ hp.ne',one_smul] at hh
lemma eigen {A:St→ₗ[ℝ] St}(h:Strong A):
  ∃(r:ℝ) (v:St),0< r∧Pos v∧A v=r•v:=by
 obtain⟨r,v,hr,hv,_,he⟩:=normEig h
 exact⟨r,v,hr,hv,he⟩
lemma Pos.bound_pos {v w:St}(hv:Pos v) (hw:Pos w):0<bound v w:=
 lt_min (divP hw.1 hv.1)
  (lt_min (divP hw.2.1 hv.2.1) (divP hw.2.2 hv.2.2))
lemma Pos.add_nonneg {v w:St}(hv:Pos v) (hw:0≤w):Pos (v+w):=
 ⟨addPN hv.1 hw.1,addPN hv.2.1 hw.2.1,
  addPN hv.2.2 hw.2.2⟩
lemma boundary {A:St→ₗ[ℝ] St}(h:Strong A)
  {v w:St}(hv:Pos v) (hw:0≤w) (hb:¬Pos w)
  {s c:ℝ}(hs:0<s) (he:A w=s•w+c•v):
  0≤c∧(c=0→w=0):=by
 by_cases h0:w=0
 ·rw[h0,map_zero,smul_zero,zeroAdd] at he
  have hc:=(smul_eq_zero.mp he.symm).resolve_right hv.ne_zero
  exact⟨hc.ge,λ _↦h0⟩
 have hc:0<c:=by
  by_contra! hn
  have ha:=(h w hw h0).add_nonneg (smul_nonneg (neg_nonneg.mpr hn) hv.nonneg)
  rw[he,neg_smul,add_neg_cancel_right] at ha
  have hp:=ha.smul (inv_pos.mpr hs)
  rw[smul_smul,inv_mul_cancel₀ hs.ne',one_smul] at hp
  exact hb hp
 exact⟨hc.le,λ e↦(hc.ne' e).elim⟩
lemma raise {A:St→ₗ[ℝ] St}(h:Strong A)
  {v:St}{r:ℝ}(hr:0< r) (hv:Pos v) (he:A v=r•v)
  {w:St}{c:ℝ}(hw:A w=r•w+c•v):
  0≤c∧(c=0→w=bound v w•v):=by
 have hem:A (w-bound v w•v)=r•(w-bound v w•v)+c•v:=by
  rw[map_sub,mapSm,he,hw,smul_sub,smul_comm (bound v w) r,add_sub_right_comm]
 have hbd:¬Pos (w-bound v w•v):=λ e↦(lt_irrefl _) (lt_bound hv e)
 obtain⟨h₁,h₂⟩:=boundary h hv (nonnegative_diff (bound_le hv w)) hbd hr hem
 exact⟨h₁,λ e↦subEq.mp (h₂ e)⟩
lemma simple {A:St→ₗ[ℝ] St}(h:Strong A)
  {v:St}{r:ℝ}(hr:0< r) (hv:Pos v) (he:A v=r•v)
  {w:St}{c:ℝ}(hw:A w=r•w+c•v):
  c=0∧∃a:ℝ,w=a•v:=by
 have hn:A (-w)=r•(-w)+(-c)•v:=by
  rw[map_neg,hw,smul_neg,neg_smul,neg_add]
 obtain⟨h₁,h₂⟩:=raise h hr hv he hw
 have hc:=leAnti (neg_nonneg.mp (raise h hr hv he hn).1) h₁
 exact⟨hc,bound v w,h₂ hc⟩
lemma compare {A:St→ₗ[ℝ] St}(h:Strong A)
  {v w:St}{r s:ℝ}(hv:Pos v) (he:A v=r•v)
  (hs:0<s) (hw:Pos w) (hf:A w=s•w):r≤s:=by
 let q:=bound v w
 have hem:A (w-q•v)=s•(w-q•v)+(q*(s-r))•v:=by
  rw[map_sub,mapSm,he,hf,smul_sub,smul_smul,smul_smul s q,mul_sub,mulC q s,
   sub_smul,sub_add_sub_cancel]
 have hbd:¬Pos (w-q•v):=λ e↦(lt_irrefl _) (lt_bound hv e)
 have hq:0<q:=hv.bound_pos hw
 have hh:=(boundary h hv (nonnegative_diff (bound_le hv w)) hbd hs hem).1
 exact subNN.mp (nnMulR hh hq)
lemma unique {A:St→ₗ[ℝ] St}(h:Strong A)
  {v w:St}{r s:ℝ}(hr:0< r) (hv:Pos v) (hm:mass v=1) (he:A v=r•v)
  (hs:0<s) (hw:Pos w) (hn:mass w=1) (hf:A w=s•w):s=r∧w=v:=by
 have hsr:=leAnti (compare h hw hf hr hv he) (compare h hv he hs hw hf)
 subst s
 have hh:A w=r•w+(0:ℝ)•v:=by rw[hf,zero_smul,addZ]
 obtain⟨_,a,ha⟩:=simple h hr hv he hh
 rw[ha,mass_smul,hm,mul_one] at hn
 exact⟨rfl,by rw[ha,hn,one_smul]⟩
lemma Strong.nonneg {A:St→ₗ[ℝ] St}(h:Strong A)
  {v:St}(hv:0≤v):0≤A v:=by
 by_cases e:v=0
 ·rw[e,map_zero]
 exact(h v hv e).nonneg
lemma dominates {A:St→ₗ[ℝ] St}(h:Strong A)
  {v w:St}{r:ℝ}(hv:Pos v) (he:A v=r•v)
  (hw:Pos w) (hf:Pos (A w-w)):1< r:=by
 by_contra! hr
 let q:=bound w v
 have hb:0≤A (v-q•w):=h.nonneg (nonnegative_diff (bound_le hw v))
 rw[map_sub,mapSm,he] at hb
 have hh:=((hf.smul (hw.bound_pos hv)).add_nonneg hb).add_nonneg
  (smul_nonneg (subNN.mpr hr) hv.nonneg)
 have eq:q•(A w-w)+(r•v-q•A w)+(1-r)•v=v-q•w:=by
  rw[smul_sub,sub_smul,one_smul]
  abel
 rw[eq] at hh
 exact(lt_irrefl _) (lt_bound hw hh)
abbrev Op:=St→L[ℝ] St
def Pair (A:Op) (p:ℝ×St):Prop:=
 0<p.1∧Pos p.2∧mass p.2=1∧A p.2=p.1•p.2
lemma pair_exists {A:Op}(h:Strong A.toLinearMap):∃p:ℝ×St,Pair A p:=by
 obtain⟨r,v,hr,hv,hm,he⟩:=normEig h
 exact⟨(r,v),hr,hv,hm,he⟩
def eig (A:Op):ℝ×St:=by
 classical
 exact if h:Strong A.toLinearMap then (pair_exists h).choose else 0
lemma eig_spec {A:Op}(h:Strong A.toLinearMap):
  0<(eig A).1∧Pos (eig A).2∧mass (eig A).2=1∧A (eig A).2=(eig A).1•(eig A).2:=by
 classical
 rw[eig,dif_pos h]
 exact(pair_exists h).choose_spec
lemma eig_eq {A:Op}(h:Strong A.toLinearMap) {p:ℝ×St}(hp:Pair A p):
  eig A=p:=by
 obtain⟨hr,hv,hm,he⟩:=eig_spec h
 obtain⟨hs,hw,hn,hf⟩:=hp
 obtain⟨e,f⟩:=unique h hs hw hn hf hr hv hm he
 exact Prod.ext e f
open Filter Function Topology
open scoped ContDiff
lemma Pos.eventually {E:Type*}[TopologicalSpace E] {x:E}{f:E→St}
  (hp:Pos (f x)) (hf:CtAt f x):∀ᶠ t in 𝓝 x,Pos (f t):=
 (cAtC.eventually_lt hf.fst hp.1).and
  ((cAtC.eventually_lt hf.snd.fst hp.2.1).and
   (cAtC.eventually_lt hf.snd.snd hp.2.2))
def u₁:St:=(1,0,0)
def u₂:St:=(0,1,0)
def u₃:St:=(0,0,1)
lemma expand (v:St):v=v.1•u₁+v.2.1•u₂+v.2.2•u₃:=by
 simp[u₁,u₂,u₃]
lemma columns {A:St→ₗ[ℝ] St}:
  Strong A↔Pos (A u₁)∧Pos (A u₂)∧Pos (A u₃):=by
 constructor
 ·intro h
  exact⟨h _ ⟨zero_le_one,leR,leR⟩ (by norm_num[u₁]),
   h _ ⟨leR,zero_le_one,leR⟩ (by norm_num[u₂]),
   h _ ⟨leR,leR,zero_le_one⟩ (by norm_num[u₃])⟩
 rintro⟨h₁,h₂,h₃⟩ v hv hn
 have h0:0≤v.1∧0≤v.2.1∧0≤v.2.2:=hv
 rw[expand v,map_add,map_add,mapSm,mapSm,mapSm]
 rcases h0.1.eq_or_lt with e|p
 ·rw[←e,zero_smul,zeroAdd]
  rcases h0.2.1.eq_or_lt with f|q
  ·rw[←f,zero_smul,zeroAdd]
   have ht:0<v.2.2:=h0.2.2.lt_of_ne λ g↦hn (Prod.ext e.symm (Prod.ext f.symm g.symm))
   exact h₃.smul ht
  exact(h₂.smul q).add_nonneg (smul_nonneg h0.2.2 h₃.nonneg)
 exact((h₁.smul p).add_nonneg (smul_nonneg h0.2.1 h₂.nonneg)).add_nonneg
  (smul_nonneg h0.2.2 h₃.nonneg)
lemma Strong.eventually {A:Op}(h:Strong A.toLinearMap):
  ∀ᶠ B:Op in 𝓝 A,Strong B.toLinearMap:=by
 have hp (v:St) (hv:Pos (A v)):∀ᶠ B:Op in 𝓝 A,Pos (B v):=
  Pos.eventually (f:=λ B:Op↦B v) hv (by fun_prop)
 obtain⟨h₁,h₂,h₃⟩:=columns.mp h
 filter_upwards[hp u₁ h₁,hp u₂ h₂,hp u₃ h₃] with B hB₁ hB₂ hB₃
 exact columns.mpr ⟨hB₁,hB₂,hB₃⟩
abbrev Coord:=Op×ℝ×St
def residual (p:Coord):Coord:=(p.1,mass p.2.2,p.1 p.2.2-p.2.1•p.2.2)
lemma residual_smooth (p:Coord):CDAt ℝ ∞ residual p:=by
 unfold residual mass
 fun_prop
lemma residual_deriv (p q:Coord):
  fderiv ℝ residual p q=
   (q.1,mass q.2.2,p.1 q.2.2+q.1 p.2.2-(p.2.1•q.2.2+q.2.1•p.2.2)):=by
 have i:=hasFDerivAt_id (𝕜:=ℝ) p
 have d:=i.fst.prodMk
  (((i.snd.snd.fst.add i.snd.snd.snd.fst).add i.snd.snd.snd.snd).prodMk
   ((i.fst.clm_apply i.snd.snd).sub (i.snd.fst.smul i.snd.snd)))
 unfold residual mass
 exact DFunLike.congr_fun d.fderiv q
lemma residual_regular {A:Op}(h:Strong A.toLinearMap) {u:ℝ×St}
  (hp:Pair A u):Injective (fderiv ℝ residual (A,u)):=by
 apply(injective_iff_map_eq_zero _).mpr
 rintro⟨D,c,w⟩ hD
 rw[residual_deriv] at hD
 change(D,mass w,A w+D u.2-(u.1•w+c•u.2))=((0,0,0):Coord) at hD
 obtain⟨rfl,hw⟩:=Prod.mk.inj hD
 obtain⟨hm,he⟩:=Prod.mk.inj hw
 rw[zero_apply,addZ] at he
 obtain⟨hr,hv,hn,hv'⟩:=hp
 obtain⟨hc,t,ht⟩:=simple h hr hv hv' (subEq.mp he)
 rw[ht,mass_smul,hn,mul_one] at hm
 rw[ht,hc,hm,zero_smul]
 rfl
lemma smooth {A:Op}(h:Strong A.toLinearMap):CDAt ℝ ∞ eig A:=by
 let p:Coord:=(A,eig A)
 have hp:Pair A (eig A):=eig_spec h
 let D:=fderiv ℝ residual p
 have inj:Injective D:=residual_regular h hp
 have sur:Surjective D:=(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp inj
 let E:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
 have reg:=residual_smooth p
 have hd:HFD residual (E:Coord→L[ℝ] Coord) p:=
  (reg.differentiableAt (by simp)).hasFDerivAt
 let i:=reg.localInverse hd (by simp)
 let f:=λ B:Op↦((B,1,0):Coord)
 have hf:CDAt ℝ ∞ f A:=by unfold f; fun_prop
 have he:f A=residual p:=by
  simp only[f,residual,p,hp.2.2.1,hp.2.2.2,sub_self]
 have hi:CDAt ℝ ∞ i (f A):=by
  rw[he]
  exact reg.to_localInverse hd (by simp)
 let g:=i∘f
 have hg:CDAt ℝ ∞ g A:=hi.comp A hf
 have ha:g A=p:=by
  rw[show g A=i (f A) from rfl,he]
  exact reg.localInverse_apply_image hd (by simp)
 have ht:Tendsto f (𝓝 A) (𝓝 (residual p)):=he▸hf.continuousAt.tendsto
 have hright:∀ᶠ B in 𝓝 A,residual (g B)=f B:=
  ht.eventually (Continuation.contDiffAt_eventually_right_inv reg hd).1
 have hv:Pos (g A).2.2:=by rw[ha]; exact hp.2.1
 have hr:0<(g A).2.1:=by rw[ha]; exact hp.1
 apply hg.snd.congr_of_eventuallyEq
 filter_upwards[hright,h.eventually,Pos.eventually (f:=λ B↦(g B).2.2) hv hg.continuousAt.snd.snd,
  cAtC.eventually_lt hg.continuousAt.snd.fst hr] with B hB hs hvB hrB
 obtain⟨e₁,e₂⟩:=Prod.mk.inj hB
 obtain⟨hm,heq⟩:=Prod.mk.inj e₂
 rw[e₁] at heq
 exact eig_eq hs ⟨hrB,hvB,hm,subEq.mp heq⟩
end Bsn.Perron
end
section
namespace Bsn
open Function Set
def transM (b:ℝ) (X:Fn) (t:ℝ):St→L[ℝ] St:=by
 classical
 by_cases h:Cts X
 ·let φ:=λ w↦(minorEx b h w).choose
  have ds (w:St):=(minorEx b h w).choose_spec
  refine LinearMap.toContinuousLinearMap ?_
  refine{toFun:=λ w↦φ w t,map_add':=?_,map_smul':=?_}
  ·intro u v
   have hd (s:ℝ):HD (λ z↦φ u z+φ v z)
     (minor b (X s) (φ u s+φ v s)) s:=
    (((ds u).1 s).add ((ds v).1 s)).congr_deriv (map_add (minorOp b (X s)) _ _).symm
   have hi:φ (u+v) 0=φ u 0+φ v 0:=by
    simp only[φ,(ds _).2]
   exact congrFun (minor_unique h (ds (u+v)).1 hd hi) t
  intro r v
  have hd (s:ℝ):HD (λ z↦r•φ v z)
    (minor b (X s) (r•φ v s)) s:=
   (((ds v).1 s).const_smul r).congr_deriv (mapSm (minorOp b (X s)) r _).symm
  have hi:φ (r•v) 0=r•φ v 0:=by simp only[φ,(ds _).2]
  exact congrFun (minor_unique h (ds (r•v)).1 hd hi) t
 exact 0
lemma transition_apply (b:ℝ) {X:Fn}(hc:Cts X) (w:St) (t:ℝ):
  transM b X t w=(minorEx b hc w).choose t:=by
 unfold transM
 rw[dif_pos hc]
 rfl
lemma trD (b:ℝ) {X:Fn}(hc:Cts X) (w:St) (t:ℝ):
  HD (λ u↦transM b X u w) (minor b (X t) (transM b X t w)) t:=by
 simp only[transition_apply b hc]
 exact(minorEx b hc w).choose_spec.1 t
lemma tr0 (b:ℝ) {X:Fn}(hc:Cts X) (w:St):
  transM b X 0 w=w:=by
 rw[transition_apply b hc]
 exact(minorEx b hc w).choose_spec.2
lemma trPos {b T:ℝ}{X:Fn}(hb:0<b) (hb':b<1)
  (hx:∀t,0<X t) (hc:Cts X) (ht:0<T):
  Perron.Strong (transM b X T).toLinearMap:=by
 intro w hw hn
 exact FloqP.positive hb hb' hx (λ u↦transM b X u w)
  (λ u _↦trD b hc w u) (by rw[tr0 b hc]; exact hw)
  (by rw[tr0 b hc]; exact hn) _ ht
lemma transition_lift {b T r:ℝ}{X:Fn}(hb:0<b) (hb':b<1)
  (hx:∀t,0<X t) (hc:Cts X) (ht:0<T) (hp:Per X T)
  {v:St}(hr:0< r) (hv:Perron.Pos v) (he:transM b X T v=r•v):
  Nonempty (HG.Minors b T r X):=by
 apply FloqP.lift hb hb' hx hc ht hp hr (λ u↦transM b X u v)
  (trD b hc v)
 ·rw[tr0 b hc]; exact hv.nonneg
 ·rw[tr0 b hc]; exact hv.ne_zero
 rw[tr0 b hc]; exact he
lemma multiplier {b m:ℝ}(hb:0<b) (hb':b<1) (c:Cy m b)
  (T:ℝ) (ht:Sh.fund c T):
  ∃r:ℝ,Nonempty (HG.Minors b T r c.x):=by
 have hx:=λ t↦(c.eqs.1 t).1
 have hc:Cts c.x:=
  contIff.mpr λ t↦(c.eqs.2.1 t).1.continuousAt
 obtain⟨r,v,hr,hv,he⟩:=Perron.eigen (trPos hb hb' hx hc ht.1)
 exact⟨r,transition_lift hb hb' hx hc ht.1 (λ t↦(ht.2.1 t).1) hr hv he⟩
end Bsn
end
section
namespace Orient.AdjFlow
open Function Filter Topology Set Bsn Physical
def coeff (k:ℝ) (X:Fn):Fn:=λ s↦X (-s/k)
def ret (b T k:ℝ) (X:Fn):=transM b (coeff k X) (k*T)
def sol (b T k:ℝ) (X:Fn) (t:ℝ):=
 transM b (coeff k X) (-k*t) (Perron.eig (ret b T k X)).2
structure Wave (b T k σ:ℝ) (X A B G:Fn):Prop where
 pos:∀t,0<A t∧0<B t∧0<G t
 per:∀t,A (t+T)=σ⁻¹*A t∧B (t+T)=σ⁻¹*B t∧G (t+T)=σ⁻¹*G t
 eqs:∀t,HD A (k*(A t-p b*X t*G t)) t∧
  HD B (k*((1-b)*B t-A t)) t∧HD G (k*(b*G t-B t)) t
private lemma cont_coeff {k:ℝ}{X:Fn}(hc:Cts X):Cts (coeff k X):=
 hc.comp (cId.neg.div_const k)
lemma strong {b T k:ℝ}{X:Fn}(hb:0<b) (hb':b<1)
  (hx:∀t,0<X t) (hc:Cts X) (ht:0<T) (hk:0<k):
  Perron.Strong (ret b T k X).toLinearMap:=
 trPos hb hb' (λ s↦hx (-s/k)) (cont_coeff hc) (mulP hk ht)
lemma wave {b T k:ℝ}{X:Fn}(hb:0<b) (hb':b<1)
  (hx:∀t,0<X t) (hc:Cts X) (ht:0<T) (hp:Per X T) (hk:0<k):
  Wave b T k (Perron.eig (ret b T k X)).1 X
   (λ t↦(sol b T k X t).2.2) (λ t↦(sol b T k X t).2.1)
   (λ t↦(sol b T k X t).1):=by
 let v:=(Perron.eig (ret b T k X)).2
 let σ:=(Perron.eig (ret b T k X)).1
 let f:=λ t↦transM b (coeff k X) t v
 have d:=trD b (cont_coeff (k:=k) hc) v
 have h₀:f 0=v:=tr0 b (cont_coeff hc) v
 have per:Per (coeff k X) (k*T):=by
  intro s
  unfold coeff
  rw[neg_add,add_div,neg_div k (k*T),mulDivL _ hk.ne',←sub_eq_add_neg]
  exact hp.sub_eq _
 obtain⟨hσ,hv,_,he⟩:=Perron.eig_spec (strong hb hb' hx hc ht hk)
 have hret:f (k*T)=σ•f 0:=by rw[h₀]; exact he
 obtain⟨pos,shift⟩:=FloqP.extend hb hb' (λ s↦hx (-s/k))
  (cont_coeff hc) (mulP hk ht) per hσ f d
  (by rw[h₀]; exact hv.nonneg) (by rw[h₀]; exact hv.ne_zero) hret
 constructor
 ·intro t
  have h:=pos (-k*t)
  exact⟨h.2.2,h.2.1,h.1⟩
 ·intro t
  have h:sol b T k X (t+T)=σ⁻¹•sol b T k X t:=by
   change f (-k*(t+T))=σ⁻¹•f (-k*t)
   conv_rhs=>rw[show-k*t=-k*(t+T)+k*T by ring,shift]
   exact(inv_smul_smul₀ hσ.ne' _).symm
  rw[h]
  exact⟨rfl,rfl,rfl⟩
 intro t
 have d':=((d (-k*t)).scomp t ((dId t).const_mul (-k))).hasFDerivAt
 have hx':coeff k X (-k*t)=X t:=by
  unfold coeff
  congr 1
  field_simp
 refine⟨d'.snd.snd.hasDerivAt.congr_deriv ?_,d'.snd.fst.hasDerivAt.congr_deriv ?_,
  d'.fst.hasDerivAt.congr_deriv ?_⟩<;>
  simp only[hx']<;>simp[minor,sol,p,v]<;>ring
lemma Wave.identify {b T k r σ:ℝ}{X A B G w n z:Fn}
  (a:Wave b T k σ X A B G) (hb:b≤1/2) (ht:0<T) (hs:0<σ)
  (pos:0<w 0∧0≤n 0∧0≤z 0)
  (per:∀t,w (t+T)=r*w t∧n (t+T)=r*n t∧z (t+T)=r*z t)
  (eqs:∀t,HD w (k*(n t-b*w t)) t∧
   HD n (k*(z t-(1-b)*n t)) t∧HD z (k*(p b*X t*w t-z t)) t):
  σ=r:=by
 let c:=1-b
 let C:Fn:=λ t↦n t+c*w t
 let D:Fn:=λ t↦z t+c*n t+c*(c-b)*w t
 let L:Fn:=λ t↦A t*w t+B t*C t+G t*D t
 have d (t:ℝ):HD L 0 t:=by
  obtain⟨dw,dn,dz⟩:=eqs t
  obtain⟨da,db,dg⟩:=a.eqs t
  have dw':HD w (k*(C t-w t)) t:=by
   apply dw.congr_deriv
   unfold C c
   ring
  have dc:HD C (k*(D t-c*C t)) t:=by
   apply(dn.add (dw.const_mul c)).congr_deriv
   unfold C D c
   ring
  have dd:HD D (k*(p b*X t*w t-b*D t)) t:=by
   apply((dz.add (dn.const_mul c)).add (dw.const_mul (c*(c-b)))).congr_deriv
   unfold D c
   ring
  apply(((da.mul dw').add (db.mul dc)).add (dg.mul dd)).congr_deriv
  unfold c
  ring
 have mono:=monoD (f':=λ _↦0) d (λ _↦leR)
 have anti:=antitone_of_hasDerivAt_nonpos (f':=λ _↦0) d (λ _↦leR)
 have hL:L T=L 0:=leAnti (anti ht.le) (mono ht.le)
 have h:L (0+T)=σ⁻¹*r*L 0:=by
  obtain⟨e,f,g⟩:=a.per 0
  obtain⟨u,v,y⟩:=per 0
  unfold L C D
  rw[e,f,g,u,v,y]
  ring
 have posL:0<L 0:=by
  obtain⟨ha,hb',hg⟩:=a.pos 0
  obtain⟨hw,hn,hz⟩:=pos
  have hc:0<c:=by unfold c; linarith only[hb]
  have hcb:0≤c-b:=by unfold c; linarith only[hb]
  unfold L C D
  positivity
 rw[zeroAdd,hL] at h
 exact(inv_mul_eq_one₀ hs.ne').mp
  (mul_right_cancel₀ posL.ne' (h.symm.trans (oneM _).symm))
lemma single {b T r:ℝ}{X:Fn}(hb:0<b) (hb':b≤1/2)
  (hx:∀t,0<X t) (hc:Cts X) (ht:0<T) (hp:Per X T)
  (w:HG.Minors b T r X):
  ∃A B G:Fn,(∀t,0<A t∧0<B t∧0<G t)∧
   (∀t,A (t+T)=r⁻¹*A t∧B (t+T)=r⁻¹*B t∧G (t+T)=r⁻¹*G t)∧
   ∀t,HD A (A t-(b*(1-b)*X t)*G t) t∧
    HD B ((1-b)*B t-A t) t∧HD G (b*G t-B t) t:=by
 have hb₁:b<1:=by linarith only[hb']
 have a:=wave hb hb₁ hx hc ht hp one_pos
 have hs:=(Perron.eig_spec (strong hb hb₁ hx hc ht one_pos)).1
 have h:=a.identify hb' ht hs (w.pos 0) w.per
  (λ t↦by simpa only[p,oneM] using w.eqs t)
 rw[h] at a
 exact⟨_,_,_,a.pos,a.per,λ t↦by simpa only[p,oneM] using a.eqs t⟩
private abbrev Full:=(ℝ×ℝ)×St×St
private def dyn (b:ℝ) (y:Full):Full:=
 ((0,0),(-y.1.1)•(field y.1.2 b y.2.1),y.1.1•(minor b y.2.1.1 y.2.2))
private lemma lip (b:ℝ):LLip (dyn b):=by
 have h:ContDiff ℝ 1 (dyn b):=by unfold dyn field minor; fun_prop
 exact h.locallyLipschitz
private structure Valid {b:ℝ}{M R:Fn}(d:Fam b M R) (z:ℝ):Prop where
 k:0<d.scale z
 cm:CtAt M z
 ck:CtAt d.scale z
 cx:∀t,CtAt d.X (z,t)
 cv:CtAt d.v (z,0)
 ca:CtAt d.a (z,0)
 dx:∀t,HD (λ u↦d.X (z,u)) (d.scale z*(d.v (z,t)*d.X (z,t))) t
 dv:∀t,HD (λ u↦d.v (z,u)) (d.scale z*d.a (z,t)) t
 da:∀t,HD (λ u↦d.a (z,u))
  (d.scale z*acc b (M z) (d.X (z,t)) (d.v (z,t)) (d.a (z,t))) t
private lemma Valid.cont {b z:ℝ}{M R:Fn}{d:Fam b M R}(h:Valid d z):
  Cts (λ t↦d.X (z,t)):=
 contIff.mpr λ t↦(h.dx t).continuousAt
private def aug {b:ℝ}{M R:Fn}(d:Fam b M R) (u:St) (z t:ℝ):Full:=
 ((d.scale z,M z),(d.X (z,-t),d.v (z,-t),d.a (z,-t)),
  transM b (coeff (d.scale z) (λ s↦d.X (z,s))) (d.scale z*t) u)
private lemma runs {b z:ℝ}{M R:Fn}{d:Fam b M R}(h:Valid d z) (u:St):
  Sh.Aug.Runs (dyn b) (aug d u z):=by
 intro t _
 have dx:=(h.dx (-t)).comp t (dId t).neg
 have dv:=(h.dv (-t)).comp t (dId t).neg
 have da:=(h.da (-t)).comp t (dId t).neg
 have dp:HD (λ s↦((d.X (z,-s),d.v (z,-s),d.a (z,-s)):St))
   ((-d.scale z)•field (M z) b (d.X (z,-t),d.v (z,-t),d.a (z,-t))) t:=by
  apply(dx.prodMk (dv.prodMk da)).congr_deriv
  ext<;>simp only[field,acc,p,Prod.smul_fst,Prod.smul_snd,smEq]<;>ring
 have d₁:=trD b (cont_coeff (k:=d.scale z) h.cont) u (d.scale z*t)
 have h₁:coeff (d.scale z) (λ s↦d.X (z,s)) (d.scale z*t)=d.X (z,-t):=by
  unfold coeff
  rw[neg_div,mulDivL _ h.k.ne']
 have du:=d₁.scomp t ((dId t).const_mul (d.scale z))
 rw[mul_one,h₁] at du
 exact(dConst t (d.scale z,M z)).prodMk (dp.prodMk du)
private lemma continuous_return {b:ℝ}{M R:Fn}(d:Fam b M R)
  (h:∀ᶠ z in 𝓝 (0:ℝ),Valid d z):
  CtAt (λ z↦ret b d.T (d.scale z) (λ t↦d.X (z,t))) 0:=by
 let U:={z | Valid d z}
 have hU:U∈𝓝 (0:ℝ):=h
 apply continuousAt_clm_apply.mpr
 intro u
 have init:CtOn (λ z↦aug d u z 0) U:=by
  intro z hz
  change Valid d z at hz
  have hp:CtAt (λ y:ℝ↦(y,(0:ℝ))) z:=
   cAtId.prodMk cAtC
  have hi:CtAt (λ y↦((d.scale y,M y),
    (d.X (y,0),d.v (y,0),d.a (y,0)),u)) z:=
   (hz.ck.prodMk hz.cm).prodMk
    (((hz.cx 0).comp (f:=λ y:ℝ↦(y,(0:ℝ))) hp).prodMk
     ((hz.cv.comp (f:=λ y:ℝ↦(y,(0:ℝ))) hp).prodMk (hz.ca.comp (f:=λ y:ℝ↦(y,(0:ℝ))) hp)) |>.prodMk cAtC)
  have he:Set.EqOn (λ y↦aug d u y 0)
    (λ y↦((d.scale y,M y),(d.X (y,0),d.v (y,0),d.a (y,0)),u)) U:=by
   intro y hy
   change Valid d y at hy
   simp only[aug,neg_zero,mulZ,tr0 b (cont_coeff hy.cont)]
  exact hi.continuousWithinAt.congr he (he hz)
 have endmap:=Sh.Aug.joint (lip b)
  (λ z hz↦runs (show Valid d z from hz) u) init (cConst (y:=d.T))
  (T:=d.T) (λ _ _↦⟨d.posT.le,leR⟩)
 exact(endmap.snd.snd 0 h.self_of_nhds).continuousAt hU
private lemma minimum {f g:Fn}{T c:ℝ}(ht:0<T) (hc:0<c)
  (per:Per f T) (der:∀t,HD f (g t-c*f t) t) (hg:∀t,0<g t):
  ∀t,0<f t:=by
 have cont:Cts f:=contIff.mpr λ t↦(der t).continuousAt
 obtain⟨s,_,h⟩:=ccIcc.exists_isMinOn
  (nonempty_Icc.mpr (leAddR ht.le:(0:ℝ)≤0+T)) cont.continuousOn
 have hm (t:ℝ):f s≤f t:=by
  have mem:f t∈f '' Icc 0 (0+T):=by
   rw[per.image_Icc ht]
   exact inRng t
  obtain⟨u,hu,e⟩:=mem
  exact e▸minIff.mp h u hu
 have hmin:LMin f s:=Eventually.of_forall hm
 have e:=subEq.mp (hmin.hasDerivAt_eq_zero (der s))
 have hs:0<f s:=posMulR (e▸hg s) hc.le
 exact λ t↦hs.trans_le (hm t)
private lemma initial_sign {b:ℝ}{M R:Fn}(d:Fam b M R) (hr:R 0=1):
  ∀ᶠ z in 𝓝 (0:ℝ),0<d.w (z,0)∧0≤d.n (z,0)∧0≤d.r (z,0):=by
 have pos:0<p b:=mulP d.hb (subP.mpr d.hb')
 have r:=minimum (g:=λ t↦p b*d.X (0,t)*d.w (0,t)) d.posT one_pos
  (d.perr.base_per hr)
  (λ t↦by simpa only[oneM,base] using d.hr.at_zero d.unit t)
  (λ t↦mulP (mulP pos (d.pos t).1) (d.posw t))
 have n:=minimum (g:=base d.r) d.posT (subP.mpr d.hb')
  (d.pern.base_per hr) (λ t↦d.hn.at_zero d.unit t) r
 have h {F:Surf}(hs:Smooth F) (hp:0<base F 0):
   ∀ᶠ z in 𝓝 (0:ℝ),0<F (z,0):=
  cAtC.eventually_lt (hs.diff 0).continuousAt hp
 filter_upwards[h d.sw (d.posw 0),h d.sn (n 0),h d.sr (r 0)] with z hw hn hz
 exact⟨hw,hn.le,hz.le⟩
private lemma positive_X {b:ℝ}{M R:Fn}(d:Fam b M R):
  ∀ᶠ z in 𝓝 (0:ℝ),∀t,0<d.X (z,t):=by
 have hl:∀ᶠ z in 𝓝 (0:ℝ),∀t∈Icc 0 (0+d.T),0<d.X (z,t):=
  ccIcc.eventually_forall_of_forall_eventually (P:=λ z t↦0<d.X (z,t))
   (λ t _↦cAtC.eventually_lt (d.sX t).continuousAt (d.pos t).1)
 filter_upwards[hl,d.perX] with z h hp
 intro t
 have mem:d.X (z,t)∈(λ u↦d.X (z,u)) '' Icc 0 (0+d.T):=by
  rw[hp.image_Icc d.posT]
  exact inRng t
 obtain⟨u,hu,e⟩:=mem
 exact e▸h u hu
lemma forFamily {b:ℝ}{M R:Fn}(d:Fam b M R)
  (hb:b≤1/2) (hm:1<M 0) (hr:R 0=1) (cR:CtAt R 0)
  (cm:CDAt ℝ 1 M 0) (ck:CDAt ℝ 1 d.scale 0)
  (sx:∀ᶠ z in 𝓝 (0:ℝ),∀t,CDAt ℝ 2 d.X (z,t))
  (sv:∀ᶠ z in 𝓝 (0:ℝ),∀t,CDAt ℝ 2 d.v (z,t))
  (sa:∀ᶠ z in 𝓝 (0:ℝ),∀t,CDAt ℝ 2 d.a (z,t))
  (atTrough:∀ᶠ z in 𝓝 (0:ℝ),d.v (z,0)=0)
  (up:0<d.a (0,0)) (orient:vary d.X 0<0):Nonempty (AdjF d):=by
 have hk:∀ᶠ z in 𝓝 (0:ℝ),0<d.scale z:=
  cAtC.eventually_lt ck.continuousAt (by rw[d.unit]; exact one_pos)
 have h:∀ᶠ z in 𝓝 (0:ℝ),Valid d z:=by
  filter_upwards[hk,cm.eventually (by simp),ck.eventually (by simp),sx,sv,sa,
   d.hX,d.hv,d.ha] with z k m e x v a dx dv da
  exact⟨k,m.continuousAt,e.continuousAt,λ t↦(x t).continuousAt,
   (v 0).continuousAt,(a 0).continuousAt,dx,dv,da⟩
 let F:=λ z↦ret b d.T (d.scale z) (λ t↦d.X (z,t))
 let Y:=λ z↦sol b d.T (d.scale z) (λ t↦d.X (z,t))
 let A:Surf:=λ q↦(Y q.1 q.2).2.2
 let B:Surf:=λ q↦(Y q.1 q.2).2.1
 let G:Surf:=λ q↦(Y q.1 q.2).1
 have cy:CtAt (λ z↦Y z 0) 0:=by
  have hs:Perron.Strong (F 0).toLinearMap:=
   strong d.hb d.hb' (positive_X d).self_of_nhds h.self_of_nhds.cont d.posT hk.self_of_nhds
  have cf:CtAt F 0:=continuous_return d h
  have ce:CtAt (λ z↦(Perron.eig (F z)).2) 0:=
   ((Perron.smooth hs).continuousAt.comp cf).snd
  apply ce.congr_of_eventuallyEq
  filter_upwards[h] with z hz
  simp only[Y,sol,F,mulZ,tr0 b (cont_coeff hz.cont)]
 have hwave:∀ᶠ z in 𝓝 (0:ℝ),Wave b d.T (d.scale z) (R z)
   (λ t↦d.X (z,t)) (λ t↦A (z,t)) (λ t↦B (z,t)) (λ t↦G (z,t)):=by
  filter_upwards[h,positive_X d,d.perX,initial_sign d hr,d.perw,d.pern,d.perr,
   d.hw,d.hn,d.hr] with z hz px per pos pw pn pr dw dn dr
  have a:=wave d.hb d.hb' px hz.cont d.posT per hz.k
  have hs:=(Perron.eig_spec (strong d.hb d.hb' px hz.cont d.posT hz.k)).1
  have e:=a.identify (w:=λ t↦d.w (z,t)) (n:=λ t↦d.n (z,t))
   (z:=λ t↦d.r (z,t)) (r:=R z) hb d.posT hs pos
   (λ t↦⟨pw t,pn t,pr t⟩) (λ t↦⟨dw t,dn t,dr t⟩)
  rw[e] at a
  exact a
 exact⟨⟨A,B,G,hb,hm,hr,cR,cm,ck,sx,sv,sa,positive_X d,atTrough,up,orient,
  cy.snd.snd,cy.snd.fst,cy.fst,hwave.mono λ _ a↦a.pos,
  hwave.mono λ _ a t↦(a.per t).1,hwave.mono λ _ a t↦(a.per t).2.1,
  hwave.mono λ _ a t↦(a.per t).2.2,hwave.mono λ _ a t↦(a.eqs t).1,
  hwave.mono λ _ a t↦(a.eqs t).2.1,hwave.mono λ _ a t↦(a.eqs t).2.2⟩⟩
end Orient.AdjFlow
end
section
namespace Bsn
open Set Filter Function Topology Metric
def PosS (m b:ℝ) (p:St):Prop:=
 0<p.1∧0<m-p.2.1∧0<m-p.2.1-p.2.2/b
lemma physical_deriv {m b t:ℝ}{w:ℝ→St}(hb:0<b)
  (h:HD w (field m b (w t)) t):
  let x:=λ u↦(w u).1
  let y:=λ u↦m-(w u).2.1
  let z:=λ u↦m-(w u).2.1-(w u).2.2/b
  HD x ((m-y t)*x t) t∧HD y (b*(z t-y t)) t∧
   HD z ((1-b)*(x t-z t)) t:=by
 have d:=h.hasFDerivAt
 have dy:HD (λ u↦m-(w u).2.1) (-(w t).2.2) t:=by
  apply(d.snd.fst.hasDerivAt.const_sub m).congr_deriv
  simp[field]
 have da:HD (λ u↦(w u).2.2)
   (b*(1-b)*(m-(w t).2.1-(w t).1)-(w t).2.2) t:=by
  apply d.snd.snd.hasDerivAt.congr_deriv
  simp[field]
 refine⟨?_,dy.congr_deriv ?_,(dy.sub (da.div_const b)).congr_deriv ?_⟩
 ·apply d.fst.hasDerivAt.congr_deriv
  simp[field]
 ·field_simp
  ring
 ·field_simp
  ring
private lemma positive_of_rate {f d:ℝ→ℝ}{T:ℝ}(hT:0≤T)
  (h0:0<f 0) (df:∀t∈Icc 0 T,HD f (d t) t)
  (k:ℝ) (low:∀t∈Icc 0 T,0<f t→0≤k*f t+d t):0<f T:=by
 by_contra! h
 let B:=Icc 0 T ∩ f ⁻¹' Iic 0
 have compact:Cpct B:=(ccIcc (a:=(0:ℝ)) (b:=T)).of_isClosed_subset
  ((HasDerivAt.continuousOn df).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  inter_subset_left
 obtain⟨s,⟨hs,hs'⟩,first⟩:=compact.exists_isMinOn ⟨T,⟨hT,leR⟩,h⟩ cOnId
 change f s≤0 at hs'
 let F:=λ t↦Real.exp (k*t)*f t
 let D:=λ t↦Real.exp (k*t)*(k*f t+d t)
 have sub:Icc 0 s⊆Icc 0 T:=Icc_subset_Icc_right hs.2
 have dF (t:ℝ) (ht:t∈Icc 0 s):HD F (D t) t:=by
  apply(((dId t).const_mul k).exp.mul (df t (sub ht))).congr_deriv
  unfold D
  ring
 have mono:MonotoneOn F (Icc 0 s):=by
  refine monoOnD (f':=D) (cvxIcc _ _)
   (HasDerivAt.continuousOn dF) (λ t ht↦(dF t (intSub ht)).hasDerivWithinAt) ?_
  intro t ht
  have h':=sub (intSub ht)
  apply mulNN (expP _).le (low t h' _)
  by_contra! bad
  rw[intIcc] at ht
  exact ht.2.not_ge (minIff.mp first t ⟨h',bad⟩)
 have pos:0<F s:=(show 0<F 0 from(mulP (expP _) h0)).trans_le
  (mono ⟨leR,hs.1⟩ ⟨hs.1,leR⟩ hs.1)
 exact pos.not_ge (mulNP' (expP _).le hs')
lemma segment_positive {m b T:ℝ}{w:ℝ→St}
  (h:∀t∈Icc 0 T,HD w (field m b (w t)) t) (hb:0<b) (hb':b<1)
  (hp:PosS m b (w 0)):∀t∈Icc 0 T,PosS m b (w t):=by
 let x:=λ u↦(w u).1
 let y:=λ u↦m-(w u).2.1
 let z:=λ u↦m-(w u).2.1-(w u).2.2/b
 have d (t:ℝ) (ht:t∈Icc 0 T):=physical_deriv hb (h t ht)
 have cy:CtOn y (Icc 0 T):=HasDerivAt.continuousOn λ t ht↦(d t ht).2.1
 obtain⟨K,hK⟩:=ccIcc.exists_bound_of_continuousOn cy
 have px (t:ℝ) (ht:t∈Icc 0 T):0<x t:=by
  have sub:Icc 0 t⊆Icc 0 T:=Icc_subset_Icc_right ht.2
  refine positive_of_rate (f:=x) (d:=λ u↦(m-y u)*x u) ht.1 hp.1
   (λ u hu↦(d u (sub hu)).1) (K-m) ?_
  intro u hu pu
  rw[←add_mul]
  have up:y u≤K:=(le_abs_self _).trans (by simpa using hK u (sub hu))
  exact mulNN (by linarith only[up]) pu.le
 have pz (t:ℝ) (ht:t∈Icc 0 T):0<z t:=by
  have sub:Icc 0 t⊆Icc 0 T:=Icc_subset_Icc_right ht.2
  refine positive_of_rate (f:=z) (d:=λ u↦(1-b)*(x u-z u)) ht.1 hp.2.2
   (λ u hu↦(d u (sub hu)).2.2) (1-b) ?_
  intro u hu _
  rw[←mul_add,add_sub_cancel]
  exact(mulP (subP.mpr hb') (px u (sub hu))).le
 intro t ht
 refine⟨px t ht,?_,pz t ht⟩
 have sub:Icc 0 t⊆Icc 0 T:=Icc_subset_Icc_right ht.2
 refine positive_of_rate (f:=y) (d:=λ u↦b*(z u-y u)) ht.1 hp.2.1
  (λ u hu↦(d u (sub hu)).2.1) b ?_
 intro u hu _
 rw[←mul_add,add_sub_cancel]
 exact(mulP hb (pz u (sub hu))).le
lemma Fwd.positive {m b:ℝ}{w:ℝ→St}(h:Fwd m b w)
  (hb:0<b) (hb':b<1) (hp:PosS m b (w 0)) (t:ℝ) (ht:0≤t):
  PosS m b (w t):=
 segment_positive (T:=t) (λ u hu↦h u hu.1) hb hb' hp t ⟨ht,leR⟩
def total (m b:ℝ) (p:St):ℝ:=
 p.1+(m-p.2.1)+(m-p.2.1-p.2.2/b)
private lemma norm_bound {m b:ℝ}{p:St}
  (hm:1<m) (hb:0<b) (hb':b<1) (hp:PosS m b p):
  ‖p‖≤m+total m b p:=by
 let y:=m-p.2.1
 let z:=m-p.2.1-p.2.2/b
 have hy:0<y:=hp.2.1
 have hz:0<z:=hp.2.2
 have hx:=hp.1
 have hv:p.2.1=m-y:=(sub_sub_cancel m p.2.1).symm
 have ha:p.2.2=b*(y-z):=by
  unfold y z
  field_simp
  ring
 rw[Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
 change max |p.1| (max |p.2.1| |p.2.2|)≤m+(p.1+y+z)
 rw[hv,ha,abs_of_pos hx,max_le_iff,max_le_iff,abs_le,abs_le]
 have by':=mul_lt_of_lt_one_left hy hb'
 have bz':=mul_lt_of_lt_one_left hz hb'
 have py:=mulP hb hy
 have pz:=mulP hb hz
 constructor
 ·linarith only[hm,hy,hz]
 constructor<;>constructor<;>linarith only[hm,hy,hz,hx,by',bz',py,pz]
lemma total_bound {m b T:ℝ}{w:ℝ→St}(hm:1<m) (hb:0<b) (hb':b<1)
  (h:∀t∈Icc 0 T,HD w (field m b (w t)) t)
  (hp:PosS m b (w 0)) (hT:0≤T):
  total m b (w T)≤total m b (w 0)*Real.exp ((m+1)*T):=by
 let x:=λ u↦(w u).1
 let y:=λ u↦m-(w u).2.1
 let z:=λ u↦m-(w u).2.1-(w u).2.2/b
 let S:=λ t↦total m b (w t)
 let D:=λ t↦(m-y t)*x t+b*(z t-y t)+(1-b)*(x t-z t)
 let F:=λ t↦Real.exp (-((m+1)*t))*S t
 let G:=λ t↦Real.exp (-((m+1)*t))*(D t-(m+1)*S t)
 have dF (t:ℝ) (ht:t∈Icc 0 T):HD F (G t) t:=by
  obtain⟨dx,dy,dz⟩:=physical_deriv hb (h t ht)
  have dS:HD S (D t) t:=(dx.add dy).add dz
  apply((((dId t).const_mul (m+1)).neg.exp).mul dS).congr_deriv
  simp only[G,Pi.neg_apply]
  ring
 have anti:AntitoneOn F (Icc 0 T):=by
  refine antiOnD (f':=G) (cvxIcc _ _)
   (HasDerivAt.continuousOn dF) (λ t ht↦(dF t (intSub ht)).hasDerivWithinAt) ?_
  intro t ht
  obtain⟨hx,hy,hz⟩:=segment_positive h hb hb' hp t (intSub ht)
  change 0<x t at hx
  change 0<y t at hy
  change 0<z t at hz
  apply mulNP' (expP _).le
  change(m-y t)*x t+b*(z t-y t)+(1-b)*(x t-z t)-(m+1)*(x t+y t+z t)≤0
  linarith only[mulP (add_pos hb hy) hx,mulP (show 0<m+1+b by linarith) hy,
   mulP (show 0<m+2-2*b by linarith) hz]
 have hle:F T≤F 0:=anti ⟨leR,hT⟩ ⟨hT,leR⟩ hT
 simp only[F,mulZ,expZ,Real.exp_neg,inv_mul_eq_div,div_one] at hle
 exact(divLe (expP _)).mp hle
lemma extension_bound {m b:ℝ}{p:St}(hm:1<m) (hb:0<b) (hb':b<1)
  (hp:PosS m b p):Extension.Bounded (λ _↦field m b) p:=by
 intro T _
 refine⟨m+total m b p*Real.exp ((m+1)*T),?_⟩
 intro t ht f hf
 have pos:PosS m b (f 0):=hf.1.symm▸hp
 have bound:=total_bound hm hb hb' hf.2 pos ht.1
 rw[hf.1] at bound
 have ht':=segment_positive hf.2 hb hb' pos t ⟨ht.1,leR⟩
 have mass:0≤total m b p:=(add_pos (add_pos hp.1 hp.2.1) hp.2.2).le
 exact(norm_bound hm hb hb' ht').trans
  (add_le_add_right (bound.trans (mulLeL
   (expLe.mpr (mulLeL ht.2 (by linarith only[hm]))) mass)) _)
lemma globEx {m b:ℝ}{p:St}(hm:1<m) (hb:0<b) (hb':b<1)
  (hp:PosS m b p):∃f,Fwd m b f∧f 0=p:=by
 have reg:Extension.Regular (λ _↦field m b):=by
  refine⟨(fieldLip m b).continuous.comp cSnd,?_⟩
  intro T R
  obtain⟨K,hK⟩:=LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
   (isCompact_closedBall (0:St) R) (fieldLip m b).locallyLipschitzOn
  exact⟨K,λ _ _↦hK⟩
 obtain⟨f,hf,df⟩:=Extension.forward reg (extension_bound hm hb hb' hp)
 exact⟨f,df,hf⟩
def flow (b m:ℝ) (p:St):ℝ→St:=by
 classical
 exact if h:∃f,Fwd m b f∧f 0=p then h.choose else λ _↦p
lemma flowEx {m b:ℝ}{p:St}(hm:1<m) (hb:0<b) (hb':b<1)
  (hp:PosS m b p):Fwd m b (flow b m p)∧flow b m p 0=p:=by
 have ex:=globEx hm hb hb' hp
 unfold flow
 rw[dif_pos ex]
 exact ex.choose_spec
lemma flowSol {b:ℝ}(hb:0<b) (hb':b<1)
  (m x z:ℝ) (hm:1<m) (hx:0<x) (hz:0<z):
  let f:=flow b m (Sh.initSt b m x z)
  Fwd m b f∧f 0=Sh.initSt b m x z:=by
 apply flowEx hm hb hb'
 simp only[PosS,Sh.initSt,subZ,mulDivL _ hb.ne',
  sub_sub_cancel]
 exact⟨hx,by linarith only[hm],hz⟩
end Bsn
end
section
namespace Bsn
open Set Filter Function Topology Metric
structure InvS (m b:ℝ) (K:Set St):Prop where
 compact:Cpct K
 pos:∀p∈K,PosS m b p
 away:(m,0,0)∉K
 full:∀p∈K,∃g:ℝ→St,g 0=p∧(∀t,g t∈K)∧
  (∀t,HD g (field m b (g t)) t)
namespace InvS
def z (m b:ℝ) (p:St):=m-p.2.1-p.2.2/b
def pairs (m b:ℝ) (S:Set St):Set (St×St):=
 (S×ˢ S) ∩ {w | w.1.1≤w.2.1∧z m b w.2≤z m b w.1∧w.2.2.1≤w.1.2.1}
def gap (m b:ℝ) (w:St×St):=
 z m b w.1-z m b w.2+(w.1.2.1-w.2.2.1)
private lemma full_insert {m b:ℝ}{K:Set St}(h:InvS m b K)
  {p:St}(hp:p∈insert (m,0,0) K):
  ∃g:ℝ→St,g 1=p∧(∀t,g t∈insert (m,0,0) K)∧
   (∀t,HD g (field m b (g t)) t):=by
 rcases hp with rfl|hp
 ·refine⟨λ _↦(m,0,0),rfl,λ _↦mem_insert _ _,λ t↦?_⟩
  apply(dConst t ((m,0,0):St)).congr_deriv
  simp[field]
  rfl
 obtain⟨g,hg,hgK,dg⟩:=h.full p hp
 exact⟨λ t↦g (t-1),by simpa using hg,λ _↦inIns _ (hgK _),
  λ t↦(dg (t-1)).comp_sub_const t 1⟩
private lemma pos_insert {m b:ℝ}{K:Set St}(h:InvS m b K)
  (hm:0<m) {p:St}(hp:p∈insert (m,0,0) K):0<p.1:=by
 rcases hp with rfl|hp
 ·exact hm
 exact(h.pos p hp).1
private lemma deriv_coords {m b:ℝ}(hb:0<b) {g:ℝ→St}
  {t:ℝ}(d:HD g (field m b (g t)) t):
  HD (λ s↦(g s).1) ((g t).2.1*(g t).1) t∧
  HD (λ s↦(g s).2.1) (b*(m-(g t).2.1-z m b (g t))) t∧
  HD (λ s↦z m b (g s)) ((1-b)*((g t).1-z m b (g t))) t:=by
 obtain⟨dx,dy,dz⟩:=physical_deriv hb d
 refine⟨dx.congr_deriv (by ring),?_,dz⟩
 apply d.hasFDerivAt.snd.fst.hasDerivAt.congr_deriv
 simp[field,z]
 field_simp
private lemma eq_of_max {m b:ℝ}{K:Set St}(h:InvS m b K)
  (hm:0<m) (hb:0<b) (hb':b<1) {p q:St}
  (hpq:(p,q)∈pairs m b (insert (m,0,0) K))
  (hx:IsMaxOn (gap m b) (pairs m b (insert (m,0,0) K)) (p,q)):p=q:=by
 obtain⟨g,hg,pg,dg⟩:=h.full_insert hpq.1.1
 obtain⟨f,hf,pf,df⟩:=h.full_insert hpq.1.2
 let P:=λ t↦(f t).1-(g t).1
 let Q:=λ t↦z m b (g t)-z m b (f t)
 let R:=λ t↦(g t).2.1-(f t).2.1
 have cdg:=λ t↦deriv_coords hb (dg t)
 have cdf:=λ t↦deriv_coords hb (df t)
 have dP (t:ℝ):HD P ((f t).2.1*P t-(g t).1*R t) t:=by
  apply((cdf t).1.sub (cdg t).1).congr_deriv
  unfold P R
  ring
 have dQ (t:ℝ):HD Q ((b-1)*Q t-(1-b)*P t) t:=by
  apply((cdg t).2.2.sub (cdf t).2.2).congr_deriv
  unfold P Q
  ring
 have dR (t:ℝ):HD R (-b*R t-b*Q t) t:=by
  apply((cdg t).2.1.sub (cdf t).2.1).congr_deriv
  unfold Q R
  ring
 have pp:0≤P 1:=by unfold P; rw[hg,hf]; exact subNN.mpr hpq.2.1
 have pq:0≤Q 1:=by unfold Q; rw[hg,hf]; exact subNN.mpr hpq.2.2.1
 have pr:0≤R 1:=by unfold R; rw[hg,hf]; exact subNN.mpr hpq.2.2.2
 have comp:=Cone.interval (A:=λ t↦(f t).2.1) (B:=λ t↦(g t).1)
  one_pos hb hb' pp pq pr
  (contIff.mpr λ t↦(cdf t).2.1.continuousAt)
  (contIff.mpr λ t↦(cdg t).1.continuousAt)
  (λ t↦(h.pos_insert hm (pg t)).le) dP dQ dR
 have best (t:ℝ) (ht:t∈Icc 0 1):Q t+R t≤Q 1+R 1:=by
  obtain⟨a,c,d⟩:=comp t ht
  have he:=maxIff.mp hx (g t,f t)
   ⟨⟨pg t,pf t⟩,subNN.mp a,subNN.mp c,subNN.mp d⟩
  unfold Q R
  rw[hg,hf]
  exact he
 have sign:0≤((b-1)*Q 1-(1-b)*P 1)+(-b*R 1-b*Q 1):=by
  apply ge_of_tendsto ((dQ 1).add (dR 1)).tendsto_slope_zero_left
  filter_upwards[selfNhd,subNhd
   (ltNhd (neg_lt_zero.mpr one_pos))] with x hx₀ hx₁
  change x<0 at hx₀
  change-1<x at hx₁
  simp only[smEq,Pi.add_apply]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hx₀.le)
   (sub_nonpos.mpr (best _ ⟨by linarith only[hx₁],by linarith only[hx₀]⟩))
 have hpn:=mulNN (subNN.mpr hb'.le) pp
 have hrn:=mulNN hb.le pr
 have ep:P 1=0:=(mulEq.mp (show(1-b)*P 1=0 by
  linarith only[sign,pq,hpn,hrn])).resolve_left (subP.mpr hb').ne'
 have eq:Q 1=0:=by linarith only[sign,pq,hpn,hrn]
 have er:R 1=0:=(mulEq.mp (show b*R 1=0 by
  linarith only[sign,pq,hpn,hrn])).resolve_left hb.ne'
 unfold P at ep
 unfold Q at eq
 unfold R at er
 rw[hg,hf] at ep eq er
 unfold z at eq
 refine Prod.ext (subEq.mp ep).symm (Prod.ext (subEq.mp er) ?_)
 exact(div_left_inj' hb.ne').mp (show p.2.2/b=q.2.2/b by linarith only[eq,er])
lemma antichain {m b:ℝ}{K:Set St}(h:InvS m b K)
  (hm:0<m) (hb:0<b) (hb':b<1) {p q:St}
  (hpq:(p,q)∈pairs m b (insert (m,0,0) K)):p=q:=by
 have c:Cpct (insert ((m,0,0):St) K):=h.compact.insert _
 have cp:Cpct (pairs m b (insert (m,0,0) K)):=by
  apply(c.prod c).inter_right
  have cz:Cts (z m b):=by unfold z; fun_prop
  exact(closedLe cFst.fst cSnd.fst).inter
   ((closedLe (cz.comp cSnd) (cz.comp cFst)).inter
    (closedLe cSnd.snd.fst cFst.snd.fst))
 have cg:Cts (gap m b):=by unfold gap z; fun_prop
 obtain⟨⟨x,y⟩,ha,hmax⟩:=cp.exists_isMaxOn ⟨(p,q),hpq⟩ cg.continuousOn
 have ex:=h.eq_of_max hm hb hb' ha hmax
 subst y
 apply h.eq_of_max hm hb hb' hpq
 rw[maxIff]
 intro w hw
 refine(maxIff.mp hmax w hw).trans ?_
 simp only[gap,sub_self,addZ]
 exact addNN (subNN.mpr hpq.2.2.1) (subNN.mpr hpq.2.2.2)
lemma projection {m b:ℝ}{K:Set St}(h:InvS m b K)
  (hm:0<m) (hb:0<b) (hb':b<1)
  {p q:St}(hp:p∈K) (hq:q∈K) (hx:p.1=q.1) (hv:p.2.1=q.2.1):
  p=q:=by
 rcases le_total (z m b p) (z m b q) with hl|hl
 ·exact(h.antichain hm hb hb' (p:=q) (q:=p)
   ⟨⟨inIns _ hq,inIns _ hp⟩,hx.ge,hl,hv.le⟩).symm
 exact h.antichain hm hb hb'
  ⟨⟨inIns _ hp,inIns _ hq⟩,hx.le,hl,hv.ge⟩
lemma crest {m b:ℝ}{K:Set St}(h:InvS m b K)
  (hb:0<b) (hb':b<1) {p:St}(hp:p∈K) (hv:p.2.1=0):
  (p.1<m∧0<p.2.2)∨(m<p.1∧p.2.2<0):=by
 have hm:0<m:=by simpa[hv] using(h.pos p hp).2.1
 have hn:p≠(m,0,0):=λ e↦h.away (e▸hp)
 have pos (hx:p.1≤m):0<p.2.2:=by
  by_contra! ha
  apply hn
  apply h.antichain hm hb hb'
  refine⟨⟨inIns _ hp,mem_insert _ _⟩,hx,?_,hv.ge⟩
  simp[z,hv,divNP ha hb.le]
 have neg (hx:m≤p.1):p.2.2<0:=by
  by_contra! ha
  apply hn
  symm
  apply h.antichain hm hb hb'
  refine⟨⟨mem_insert _ _,inIns _ hp⟩,hx,?_,hv.le⟩
  simp[z,hv,div_nonneg ha hb.le]
 rcases ltTri p.1 m with hx|hx|hx
 ·exact Or.inl ⟨hx,pos hx.le⟩
 ·exact((pos hx.le).not_ge (neg hx.ge).le).elim
 exact Or.inr ⟨hx,neg hx.le⟩
end InvS
end Bsn
end
section
namespace Bsn
open Function Set
def transfer (b m:ℝ) (p:St) (t:ℝ):St→L[ℝ] St:=
 transM b (λ u↦(flow b m p (max u 0)).1) t
lemma Fwd.clamped {m b:ℝ}{f:ℝ→St}(h:Fwd m b f):
  Cts (λ u↦(f (max u 0)).1):=by
 have hc:CtOn f (Ici 0):=λ u hu↦(h u hu).continuousAt.continuousWithinAt
 exact(hc.comp_continuous (cId.max cConst) (λ u↦leMaxR u 0)).fst
lemma transferD {m b t:ℝ}{p:St}(hf:Fwd m b (flow b m p))
  (w:St) (ht:0≤t):
  HD (λ u↦transfer b m p u w)
   (minor b (flow b m p t).1 (transfer b m p t w)) t:=by
 exact(trD b hf.clamped w t).congr_deriv
  (by simp only[max_eq_left ht,transfer])
lemma transfer_zero {m b:ℝ}{p:St}(hf:Fwd m b (flow b m p)) (w:St):
  transfer b m p 0 w=w:=tr0 b hf.clamped w
lemma trStrong {m b t:ℝ}{p:St}(hm:1<m) (hb:0<b) (hb':b<1)
  (hp:PosS m b p) (ht:0<t):Perron.Strong (transfer b m p t).toLinearMap:=by
 obtain⟨hf,h₀⟩:=flowEx hm hb hb' hp
 apply trPos hb hb' _ hf.clamped ht
 intro u
 exact(hf.positive hb hb' (h₀.symm▸hp) _ (leMaxR u 0)).1
lemma Cy.positive {m b:ℝ}(c:Cy m b) (hb:0<b) (t:ℝ):
  PosS m b (c.state t):=by
 obtain⟨hx,hv,ha⟩:=c.eqs.1 t
 exact⟨hx,subP.mpr hv,subP.mpr ((divLt hb).mpr
  (by simpa only[Cy.state,mulC b] using ha))⟩
lemma Cy.flow_eq {m b:ℝ}(c:Cy m b) (hm:1<m) (hb:0<b) (hb':b<1)
  {t:ℝ}(ht:0≤t):flow b m (c.state 0) t=c.state t:=by
 obtain⟨hf,h₀⟩:=flowEx hm hb hb' (c.positive hb 0)
 exact hf.eq_on (λ u _↦c.deriv u) h₀ _ ht
lemma transfer_eq {m b t:ℝ}(c:Cy m b) (hm:1<m) (hb:0<b) (hb':b<1)
  (ht:0≤t):transfer b m (c.state 0) t=transM b c.x t:=by
 have hf:=(flowEx hm hb hb' (c.positive hb 0)).1
 have hc:Cts c.x:=
  contIff.mpr λ u↦(c.eqs.2.1 u).1.continuousAt
 apply ContinuousLinearMap.ext
 intro w
 apply minor_eqOn (b:=b) (T:=t) (X:=c.x) hc
  (f:=λ u↦transfer b m (c.state 0) u w) (g:=λ u↦transM b c.x u w)
  _ (λ u _↦trD b hc w u)
  ((transfer_zero hf w).trans (tr0 b hc w).symm) (show t∈Icc 0 t from⟨ht,leR⟩)
 intro u hu
 apply(transferD hf w hu.1).congr_deriv
 rw[c.flow_eq hm hb hb' hu.1]
 rfl
lemma identify {m b T r:ℝ}(c:Cy m b) (hm:1<m) (hb:0<b) (hb':b<1)
  (ht:Sh.fund c T) (w:HG.Minors b T r c.x):
  (Perron.eig (transfer b m (c.state 0) T)).1=r:=by
 let f:=λ t↦((w.x t,w.n t,w.r t):St)
 have df (t:ℝ):HD f (minor b (c.x t) (f t)) t:=
  (w.eqs t).1.prodMk ((w.eqs t).2.1.prodMk (w.eqs t).2.2)
 have hf:f T=r•f 0:=by
  obtain⟨e₁,e₂,e₃⟩:=w.per 0
  rw[zeroAdd] at e₁ e₂ e₃
  exact Prod.ext e₁ (Prod.ext e₂ e₃)
 have hc:Cts c.x:=
  contIff.mpr λ u↦(c.eqs.2.1 u).1.continuousAt
 have h0:0≤f 0:=⟨(w.pos 0).1.le,(w.pos 0).2⟩
 have hn:f 0≠0:=λ e↦(w.pos 0).1.ne' (argEq Prod.fst e)
 have hp:0< r:=by
  have eq:w.x T=r*w.x 0:=argEq Prod.fst hf
  exact pos_of_mul_pos_left (eq▸(w.pos T).1) (w.pos 0).1.le
 have hv:=(FloqP.extend hb hb' (λ t↦(c.eqs.1 t).1) hc ht.1
  (λ t↦(ht.2.1 t).1) hp f df h0 hn hf).1 0
 have he:transfer b m (c.state 0) T (f 0)=r•f 0:=by
  rw[transfer_eq c hm hb hb' ht.1.le]
  exact(congrFun (minor_unique hc (trD b hc (f 0)) df
   (tr0 b hc (f 0))) T).trans hf
 have h:=trStrong hm hb hb' (c.positive hb 0) ht.1
 obtain⟨hs,hu,_,hu'⟩:=Perron.eig_spec h
 exact leAnti (Perron.compare h hu hu' hp hv he) (Perron.compare h hv he hs hu hu')
end Bsn
end
section
namespace Sh.Witness
open Set Filter Topology Bsn HG RoundNine Metric
def PhysicalIVP (b:ℝ):Prop:=
 ∀m x z:ℝ,1<m→0<x→0<z→
  ∃f:ℝ→St,Fwd m b f∧f 0=initSt b m x z
def LinearIVP (b:ℝ):Prop:=
 ∀X:ℝ→ℝ,CtOn X (Ici 0)→∀w:St,∃v:ℝ→St,
  (∀t,0≤t→HD v (minor b (X t) (v t)) t)∧v 0=w
def Read (b:ℝ):Prop:=
 ∀{m T ρ:ℝ},1<m→(c:Cy m b)→0<T→
  (∀t,c.x (t+T)=c.x t∧c.v (t+T)=c.v t∧c.a (t+T)=c.a t)→
  1≤ρ→∀v:ℝ→St,
  (∀t,0≤t→HD v (minor b (c.x t) (v t)) t)→
  0≤v 0→v 0≠0→v T=ρ•v 0→∃r,cycles b m r∧1≤r
abbrev A:=Point×St×ℝ
abbrev E:=ℝ×St×St
def domain (b lo:ℝ):Set A:=
 box b lo (timeCap b lo)×ˢ (sphere 0 1 ∩ Ici 0)×ˢ Icc 0 1
lemma compact_domain (b lo:ℝ):Cpct (domain b lo):=
 ccIcc.prod (((isCompact_sphere 0 1).inter_right isClosed_Ici).prod ccIcc)
def dyn (b:ℝ) (p:E):E:=
 (0,field p.1 b p.2.1,minor b p.2.1.1 p.2.2)
lemma lip (b:ℝ):LLip (dyn b):=by
 have h:ContDiff ℝ 1 (dyn b):=by unfold dyn field minor; fun_prop
 exact h.locallyLipschitz
structure Bundle (b lo:ℝ) where
 f:A→ℝ→St
 v:A→ℝ→St
 solves:∀u∈domain b lo,Fwd u.1.1 b (f u)∧f u 0=initialPoint b u.1∧
  (∀t,0≤t→HD (v u) (minor b (f u t).1 (v u t)) t)∧v u 0=u.2.1
lemma bundle {b lo:ℝ}(hl:1<lo) (P:PhysicalIVP b) (L:LinearIVP b):
  Nonempty (Bundle b lo):=by
 have h (u:A):∃f v:ℝ→St,u∈domain b lo→
   Fwd u.1.1 b f∧f 0=initialPoint b u.1∧
   (∀t,0≤t→HD v (minor b (f t).1 (v t)) t)∧v 0=u.2.1:=by
  by_cases hu:u∈domain b lo
  ·have hl₀:=zeroLt.trans hl
   obtain⟨f,hf,fi⟩:=P _ _ _ (hl.trans_le hu.1.1.1)
    (hl₀.trans_le hu.1.1.2.1) (hl₀.trans_le hu.1.1.2.2.1)
   obtain⟨v,hv,vi⟩:=L (λ t↦(f t).1)
    (λ t ht↦(hf t ht).continuousAt.fst.continuousWithinAt) u.2.1
   exact⟨f,v,λ _↦⟨hf,fi,hv,vi⟩⟩
  ·exact⟨0,0,λ hu'↦False.elim (hu hu')⟩
 choose f v hv using h
 exact⟨⟨f,v,hv⟩⟩
def init (b:ℝ) (u:A):E:=(u.1.1,initialPoint b u.1,u.2.1)
lemma continuous_init (b:ℝ):Cts (init b):=by
 unfold init initialPoint initSt
 fun_prop
namespace Bundle
def full {b lo:ℝ}(d:Bundle b lo) (u:A) (t:ℝ):E:=
 (u.1.1,d.f u t,d.v u t)
lemma runs {b lo:ℝ}(d:Bundle b lo) {u:A}(hu:u∈domain b lo):
  Aug.Runs (dyn b) (d.full u):=by
 obtain⟨hf,_,hv,_⟩:=d.solves u hu
 exact λ t ht↦(dConst t u.1.1).prodMk ((hf t ht).prodMk (hv t ht))
lemma initial {b lo:ℝ}(d:Bundle b lo) {u:A}(hu:u∈domain b lo):
  d.full u 0=init b u:=by
 obtain⟨_,fi,_,vi⟩:=d.solves u hu
 simp only[full,init,fi,vi]
lemma contTime {b lo:ℝ}(d:Bundle b lo) {τ:A→ℝ}(ht:Cts τ)
  (hT:∀u∈domain b lo,τ u∈Icc 0 (timeCap b lo)):
  CtOn (λ u↦d.full u (τ u)) (domain b lo):=
 Aug.joint (lip b) (λ _ hu↦d.runs hu)
  ((continuous_init b).continuousOn.congr (λ _ hu↦d.initial hu)) ht hT
def shots {b lo:ℝ}(d:Bundle b lo):Set A:=
 {u | u∈domain b lo∧u.1.2.2.2.2≤u.1.2.2.2.1∧
  d.f u u.1.2.2.2.1=initialPoint b u.1∧(d.f u u.1.2.2.2.2).1≤1∧
  u.2.1=u.2.2•d.v u u.1.2.2.2.1}
lemma compact_shots {b lo:ℝ}(d:Bundle b lo):Cpct d.shots:=by
 have B:=(compact_domain b lo).isClosed
 have ct:Cts (λ u:A↦u.1.2.2.2.1):=cFst.snd.snd.snd.fst
 have cs:Cts (λ u:A↦u.1.2.2.2.2):=cFst.snd.snd.snd.snd
 have hT:=d.contTime ct (λ _ h↦⟨h.1.1.2.2.2.1,h.1.2.2.2.2.1⟩)
 have hS:=d.contTime cs (λ _ h↦⟨h.1.1.2.2.2.2,h.1.2.2.2.2.2⟩)
 have h₁:=B.isClosed_eq hT.snd.fst (continuous_init b).snd.fst.continuousOn
 have h₂:=B.isClosed_le hS.snd.fst.fst (continuousOn_const (c:=1))
 have h₃:=B.isClosed_eq (continuous_init b).snd.snd.continuousOn
  (cSnd.snd.continuousOn.smul hT.snd.snd)
 have h:d.shots=domain b lo ∩ ({u:A | u.1.2.2.2.2≤u.1.2.2.2.1} ∩
   ({u | u∈domain b lo∧d.f u u.1.2.2.2.1=initialPoint b u.1} ∩
   ({u | u∈domain b lo∧(d.f u u.1.2.2.2.2).1≤1} ∩
    {u | u∈domain b lo∧u.2.1=u.2.2•d.v u u.1.2.2.2.1}))):=by
  ext u
  simp only[shots,mem_inter_iff,mem_ofPred_eq]
  tauto
 rw[h]
 exact(compact_domain b lo).inter_right ((closedLe cs ct).inter (h₁.inter (h₂.inter h₃)))
lemma read {b lo:ℝ}(d:Bundle b lo) (hl:1<lo) (hb:0<b) (hb':b<1)
  (R:Read b) {u:A}(h:u∈d.shots):u.1.1∈FailG (cycles b) lo:=by
 obtain⟨hu,ht,he,hx,hw⟩:=h
 obtain⟨hf,hi,hv,vi⟩:=d.solves u hu
 have hm:=hl.trans_le hu.1.1.1
 have start:1<(d.f u 0).1:=by rw[hi]; exact hl.trans_le hu.1.1.2.1
 have ne:=hx.trans_lt start
 have hs:0<u.1.2.2.2.2:=
  lt_of_le_of_ne hu.1.1.2.2.2.2 (λ h↦ne.ne (by rw[←h]))
 have hT:=hs.trans_le ht
 obtain⟨c,hc,pc⟩:=extend_return hb hb' hf (zeroLt.trans start) hT hs
  (he.trans hi.symm) ne
 have eq:=hf.eq_on (show Fwd u.1.1 b c.state from λ t _↦c.deriv t) hc.symm
 have dz (t:ℝ) (ht:0≤t):
   HD (d.v u) (minor b (c.x t) (d.v u t)) t:=by
  have h':=hv t ht
  rw[eq t ht] at h'
  exact h'
 have hn:u.2.1≠0:=by
  have norm:=mem_sphere_zero_iff_norm.mp hu.2.1.1
  exact norm_pos_iff.mp (norm.symm▸zeroLt)
 have hp:0<u.2.2:=lt_of_le_of_ne hu.2.2.1 λ h↦hn (by rw[hw,←h,zero_smul])
 have hret:d.v u u.1.2.2.2.1=(u.2.2)⁻¹•d.v u 0:=by
  rw[vi,hw,inv_smul_smul₀ hp.ne']
 exact⟨hu.1.1.1,R hm c hT pc ((one_le_inv₀ hp).mpr hu.2.2.2) (d.v u) dz
  (by rw[vi]; exact hu.2.1.2) (by rw[vi]; exact hn) hret⟩
lemma normed {m b T ρ:ℝ}(c:Cy m b) (z:Minors b T ρ c.x) (h:ℝ):
  ∃v:ℝ→St,v 0∈sphere 0 1 ∩ Ici 0∧v T=ρ•v 0∧
   Aug.Runs (dyn b) (λ t↦(m,c.state (t+h),v t)):=by
 let V (t:ℝ):St:=(z.x (t+h),z.n (t+h),z.r (t+h))
 let a:=‖V 0‖⁻¹
 have hn:V 0≠0:=λ e↦(z.pos (0+h)).1.ne' (argEq Prod.fst e)
 have ha:0≤a:=inv_nonneg.mpr (norm_nonneg _)
 refine⟨λ t↦a•V t,⟨?_,?_⟩,?_,?_⟩
 ·rw[mem_sphere_zero_iff_norm,norm_smul]
  unfold a
  rw[norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
 ·obtain⟨hx,hy,hz⟩:=z.pos (0+h)
  exact⟨mulNN ha hx.le,mulNN ha hy,mulNN ha hz⟩
 ·have e:V T=ρ•V 0:=by
   unfold V
   rw[zeroAdd,add_comm T]
   obtain⟨hx,hy,hz⟩:=z.per h
   rw[hx,hy,hz]
   rfl
  change a•V T=ρ•(a•V 0)
  rw[e,smul_comm]
 ·intro t _
  refine(dConst t m).prodMk (((c.deriv _).comp_add_const t h).prodMk ?_)
  obtain⟨dx,dy,dz⟩:=z.eqs (t+h)
  exact(((dx.comp_add_const t h).const_mul a).prodMk
   (((dy.comp_add_const t h).const_mul a).prodMk
   ((dz.comp_add_const t h).const_mul a))).congr_deriv (by
    simp only[minor,V,Cy.state,Prod.smul_mk,smEq,Prod.mk.injEq]
    constructor
    ·ring
    constructor<;>ring)
lemma represent {b lo m:ℝ}(d:Bundle b lo) (hl:1<lo) (hb:0<b) (hb':b<1)
  (high:∀m r,11*(1-b)≤m→cycles b m r→ r<1)
  (fail:m∈FailG (cycles b) lo):∃u∈d.shots,u.1.1=m:=by
 obtain⟨hlo,ρ,cyc,hr⟩:=fail
 have hr₀:=zeroLt.trans_le hr
 have hm:m≤11:=le_of_not_ge (λ h↦hr.not_gt (high m ρ (by linarith only[h,hb]) cyc))
 obtain⟨c,T,hT,⟨z⟩⟩:=cyc
 obtain⟨o,h,hL,ho,hx,hi⟩:=to_crest (hl.trans_le hlo) hb hb' c hT
 have ot:o.T≤timeCap b lo:=(uniPer b lo).choose_spec m hb hb' hl hlo hm o hL
 obtain⟨s,hs,hsm⟩:=o.witness hb hb'
 obtain⟨h₁,h₂⟩:=o.upper hb hb' hm
 obtain⟨hx',-,hz'⟩:=h₂ 0
 have H:point o s∈box b lo (timeCap b lo):=
  ⟨⟨hlo,hlo.trans h₁,hlo.trans o.down,o.posT.le,hs.1⟩,
   ⟨hm,hx',hz',ot,hs.2.trans ot⟩⟩
 obtain⟨v,v₀,vT,hv⟩:=normed c z h
 let u:A:=(point o s,v 0,ρ⁻¹)
 have hu:u∈domain b lo:=
  ⟨H,v₀,(inv_pos.mpr hr₀).le,inv_le_one_of_one_le₀ hr⟩
 have he:d.full u 0=(m,c.state (0+h),v 0):=by
  rw[d.initial hu,zeroAdd]
  change(m,initSt b m (o.X 0) (o.Z 0),v 0)=_
  rw[hi]
 have eq:=Aug.Runs.eq_on (lip b) (d.runs hu) hv he
 have eqf (t:ℝ) (ht:0≤t):d.f u t=c.state (t+h):=
  argEq (λ w:E↦w.2.1) (eq t ht)
 have eqv:d.v u o.T=v (o.T):=argEq (λ w:E↦w.2.2) (eq o.T o.posT.le)
 refine⟨u,⟨hu,hs.2,?_,?_,?_⟩,rfl⟩
 ·change d.f u o.T=initSt b m (o.X 0) (o.Z 0)
  rw[eqf _ o.posT.le,hi,ho,add_comm]
  simpa only[Cy.state,Prod.mk.injEq] using hT.2.1 h
 ·change(d.f u s).1≤1
  rw[eqf _ hs.1]
  exact(hx s).symm.le.trans hsm
 ·change v 0=ρ⁻¹•d.v u o.T
  rw[eqv,ho,vT,inv_smul_smul₀ hr₀.ne']
end Bundle
lemma compact {b lo:ℝ}(hl:1<lo) (hb:0<b) (hb':b≤1/2)
  (P:PhysicalIVP b) (L:LinearIVP b) (R:Read b):
  Cpct (FailG (cycles b) lo):=by
 have hb₁:b<1:=by linarith only[hb']
 obtain⟨d⟩:=bundle hl P L
 have eq:FailG (cycles b) lo=(λ u:A↦u.1.1) '' d.shots:=by
  ext m
  constructor
  ·exact d.represent hl hb hb₁ (high hb hb')
  ·rintro⟨u,hu,rfl⟩
   exact d.read hl hb hb₁ R hu
 rw[eq]
 exact d.compact_shots.image cFst.fst
end Sh.Witness
end
section
namespace Bsn.Secant
open Filter Set Function Topology Sh.Aug ContinuousLinearMap
structure Fam {E:Type}[NACG E] [NSp ℝ E]
  (F:E→E) (L:E×E→E→L[ℝ] E) (φ:E→ℝ→E) (U:Set E):Prop where
 field:ContDiff ℝ 1 F
 diff:ContDiff ℝ 1 L
 law:∀x y:E,F x-F y=L (x,y) (x-y)
 domain:IsOpen U
 runs:∀x∈U,Runs F (φ x)
 init:∀x∈U,φ x 0=x
lemma cont {E A:Type}[NACG E] [NSp ℝ E]
  [PrSp E] [TopologicalSpace A] {F:E→E}{f:A→ℝ→E}
  {U:Set A}(hF:LLip F) (ho:IsOpen U) (hf:∀x∈U,Runs F (f x))
  (hi:CtOn (λ x↦f x 0) U) {p:A×ℝ}(hp:p.1∈U) (ht:0<p.2):
  CtAt (uncurry f) p:=by
 let V:=U×ˢ Ioo 0 (p.2+1)
 have hv:V∈𝓝 p:=
  (ho.prod isOpen_Ioo).mem_nhds ⟨hp,ht,lt_add_one _⟩
 exact(joint (r:=V) (f:=λ z↦f z.1) (T:=p.2+1) hF
  (λ _ h↦hf _ h.1) (hi.comp continuousOn_fst (λ _ h↦h.1))
  cSnd (λ _ h↦ooInCc h.2)).continuousAt hv
lemma evolution {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {L:E×E→E→L[ℝ] E}(hl:Cts L)
  {f g:ℝ→E}(hf:CtOn f (Ici 0)) (hg:CtOn g (Ici 0)):
  ∃K:ℝ→E→L[ℝ] E,K 0=.id ℝ E∧
   ∀t:ℝ,0≤t→HD K (L (f t,g t)∘L K t) t:=by
 let P:=λ t:ℝ↦(f (max t 0),g (max t 0))
 have cp:Cts P:=(hf.prodMk hg).comp_continuous
  (cId.max cConst) (λ t↦leMaxR t 0)
 obtain⟨K,dK,iK⟩:=LinT.solve
  ((compL ℝ E E E).continuous.comp (hl.comp cp)) (.id ℝ E)
 refine⟨K,iK,λ t ht↦?_⟩
 have d:HD K (L (P t)∘L K t) t:=dK t
 simpa only[P,max_eq_left ht] using d
def K {E:Type}[NACG E] [NSp ℝ E]
  (L:E×E→E→L[ℝ] E) (φ:E→ℝ→E) (q:E×E):ℝ→E→L[ℝ] E:=by
 classical
 exact if h:∃k:ℝ→E→L[ℝ] E,k 0=.id ℝ E∧∀t:ℝ,0≤t→
    HD k (L (φ q.1 t,φ q.2 t)∘L k t) t
  then h.choose else λ _↦0
lemma Fam.eqn {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}{L:E×E→E→L[ℝ] E}
  {φ:E→ℝ→E}{U:Set E}(h:Fam F L φ U)
  {p q:E}(hp:p∈U) (hq:q∈U):
  K L φ (p,q) 0=.id ℝ E∧
   ∀t:ℝ,0≤t→HD (K L φ (p,q)) (L (φ p t,φ q t)∘L K L φ (p,q) t) t:=by
 have ex:=evolution (f:=φ p) (g:=φ q) h.diff.continuous
  (λ _ ht↦(h.runs _ hp _ ht).continuousAt.continuousWithinAt)
  (λ _ ht↦(h.runs _ hq _ ht).continuousAt.continuousWithinAt)
 unfold K
 rw[dif_pos ex]
 exact ex.choose_spec
lemma Fam.applied {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}{L:E×E→E→L[ℝ] E}
  {φ:E→ℝ→E}{U:Set E}(h:Fam F L φ U)
  {p q:E}(hp:p∈U) (hq:q∈U) (u:E) (t:ℝ) (ht:0≤t):
  HD (λ t↦K L φ (p,q) t u)
   (L (φ p t,φ q t) (K L φ (p,q) t u)) t:=by
 apply(((h.eqn hp hq).2 t ht).clm_apply (dConst t u)).congr_deriv
 rw[map_zero,addZ]
 rfl
lemma Fam.exact {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}{L:E×E→E→L[ℝ] E}
  {φ:E→ℝ→E}{U:Set E}(h:Fam F L φ U)
  {p q:E}(hp:p∈U) (hq:q∈U) (T:ℝ) (ht:0≤T):
  φ p T-φ q T=K L φ (p,q) T (p-q):=by
 let A:=λ t↦L (φ p t,φ q t)
 have hc:CtOn A (Icc 0 T):=λ t hs↦
  (h.diff.continuous.continuousAt.comp
   ((h.runs _ hp _ hs.1).continuousAt.prodMk (h.runs _ hq _ hs.1).continuousAt)).continuousWithinAt
 obtain⟨C,hC⟩:=ccIcc.exists_bound_of_continuousOn hc
 have hl (t:ℝ) (hs:t∈Ico 0 T):LipschitzWith C.toNNReal (A t):=
  lipschitzWith_of_opNorm_le ((hC t (coInCc hs)).trans (Real.le_coe_toNNReal _))
 have df (t:ℝ) (hs:0≤t):
   HD (λ t↦φ p t-φ q t) (A t (φ p t-φ q t)) t:=by
  exact((h.runs _ hp t hs).sub (h.runs _ hq t hs)).congr_deriv (h.law _ _)
 have dg:=h.applied hp hq (p-q)
 exact odeUnique (v:=λ t↦A t) (s:=λ _↦univ)
  (K:=C.toNNReal) (λ t hs↦(hl t hs).lipschitzOnWith)
  (λ t hs↦(df t hs.1).continuousAt.continuousWithinAt)
  (λ t hs↦(df t hs.1).hasDerivWithinAt) (λ _ _↦trivial)
  (λ t hs↦(dg t hs.1).continuousAt.continuousWithinAt)
  (λ t hs↦(dg t hs.1).hasDerivWithinAt) (λ _ _↦trivial)
  (by simp only[h.init _ hp,h.init _ hq,(h.eqn hp hq).1,id_apply])
  (show T∈Icc 0 T from⟨ht,leR⟩)
lemma Fam.continuous_K {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}{L:E×E→E→L[ℝ] E}
  {φ:E→ℝ→E}{U:Set E}(h:Fam F L φ U)
  {p q:E}(hp:p∈U) (hq:q∈U) {T:ℝ}(ht:0<T):
  CtAt (uncurry (K L φ)) ((p,q),T):=by
 let D:=λ a:(E×E)×(E→L[ℝ] E)↦((F a.1.1,F a.1.2),L a.1∘L a.2)
 let ψ:=λ (z:E×E) (t:ℝ)↦((φ z.1 t,φ z.2 t),K L φ z t)
 have hD:ContDiff ℝ 1 D:=
  ((h.field.comp contDiff_fst.fst).prodMk
   (h.field.comp contDiff_fst.snd)).prodMk ((h.diff.comp contDiff_fst).clm_comp contDiff_snd)
 have dh (z:E×E) (hz:z∈U×ˢ U):Runs D (ψ z):=
  λ t hs↦((h.runs _ hz.1 t hs).prodMk (h.runs _ hz.2 t hs)).prodMk
   ((h.eqn hz.1 hz.2).2 t hs)
 have hi:CtOn (λ z↦ψ z 0) (U×ˢ U):=by
  apply(cOnId.prodMk (continuousOn_const (c:=ContinuousLinearMap.id ℝ E))).congr
  intro z hz
  simp only[ψ,h.init _ hz.1,h.init _ hz.2,(h.eqn hz.1 hz.2).1,id_eq]
 exact(cont (p:=((p,q),T)) hD.locallyLipschitz
  (h.domain.prod h.domain) dh hi ⟨hp,hq⟩ ht).snd
lemma Fam.initial {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}{L:E×E→E→L[ℝ] E}
  {φ:E→ℝ→E}{U:Set E}(h:Fam F L φ U)
  {p:E}(hp:p∈U) {T:ℝ}(ht:0<T):
  HFD (λ q↦φ q T) (K L φ (p,p) T) p:=by
 have hc:CtAt (λ q↦K L φ (q,p) T) p:=
  (h.continuous_K hp hp ht).comp_of_eq
   ((cAtId.prodMk cAtC).prodMk cAtC) rfl
 rw[hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
 intro ε he
 filter_upwards[h.domain.mem_nhds hp,Metric.tendsto_nhds.mp hc ε he] with q hq hs
 rw[dist_eq_norm] at hs
 rw[h.exact hq hp T ht.le,←sub_apply]
 exact(le_opNorm _ _).trans (mulLeR hs.le (norm_nonneg _))
def derivative {E:Type}[NACG E] [NSp ℝ E]
  (F:E→E) (L:E×E→E→L[ℝ] E) (φ:E→ℝ→E) (p:E) (T:ℝ):
  E×ℝ→L[ℝ] E:=
 (K L φ (p,p) T).coprod (ContinuousLinearMap.toSpanSingleton ℝ (F (φ p T)))
lemma Fam.strict {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}{L:E×E→E→L[ℝ] E}
  {φ:E→ℝ→E}{U:Set E}(h:Fam F L φ U)
  {p:E}(hp:p∈U) {T:ℝ}(ht:0<T):
  HSFD (uncurry φ) (derivative F L φ p T) (p,T):=by
 have hg:∀ᶠ z in 𝓝 (p,T),z∈U×ˢ Ioi (0:ℝ):=
  (h.domain.prod isOpen_Ioi).mem_nhds ⟨hp,ht⟩
 have hi:CtOn (λ q↦φ q 0) U:=cOnId.congr h.init
 have hc:CtAt (uncurry φ) (p,T):=
  cont (p:=(p,T)) h.field.locallyLipschitz h.domain h.runs hi hp ht
 refine hasStrictFDerivAt_uncurry_coprod (u:=(p,T)) (f:=φ) (f₁:=λ q↦K L φ (q,q))
  (f₂:=λ q t↦ContinuousLinearMap.toSpanSingleton ℝ (F (φ q t))) ?_ ?_ ?_ ?_
 ·exact hg.mono λ _ hz↦h.initial hz.1 hz.2
 ·exact hg.mono λ z hz↦(h.runs _ hz.1 _ (le_of_lt hz.2)).hasFDerivAt
 ·exact(h.continuous_K hp hp ht).comp_of_eq
   ((continuousAt_fst.prodMk continuousAt_fst).prodMk continuousAt_snd) rfl
 ·exact(ContinuousLinearMap.smulRightL ℝ ℝ E (.id ℝ ℝ)).continuous.continuousAt.comp
   (h.field.continuous.continuousAt.comp hc)
end Bsn.Secant
end
section
namespace Bsn.Secant
open Set Function Topology Filter Sh.Aug ContinuousLinearMap
open scoped ContDiff
def slope {E:Type}[NACG E] [NSp ℝ E]
  (A:E→L[ℝ] E) (B:E→L[ℝ] E→L[ℝ] E) (z:E×E):=
 A+B z.1+B.flip z.2
lemma quadratic {E:Type}[NACG E] [NSp ℝ E]
  {F:E→E}(A:E→L[ℝ] E) (B:E→L[ℝ] E→L[ℝ] E)
  (hq:∀x:E,F x=F 0+A x+B x x) {n:WithTop ℕ∞}:
  ContDiff ℝ n F:=by
 rw[show F=λ x↦F 0+A x+B x x from funext hq]
 exact(contDiff_const.add A.contDiff).add (B.contDiff.clm_apply contDiff_id)
lemma quadratic_family {E:Type}[NACG E] [NSp ℝ E]
  {F:E→E}{φ:E→ℝ→E}{U:Set E}
  (A:E→L[ℝ] E) (B:E→L[ℝ] E→L[ℝ] E) (hq:∀x:E,F x=F 0+A x+B x x)
  (ho:IsOpen U) (runs:∀x∈U,Runs F (φ x)) (init:∀x∈U,φ x 0=x):
  Fam F (slope A B) φ U:=by
 refine⟨quadratic A B hq,?_,?_,ho,runs,init⟩
 ·exact(contDiff_const.add (B.contDiff.comp contDiff_fst)).add
   (B.flip.contDiff.comp contDiff_snd)
 ·intro x y
  rw[hq x,hq y]
  simp only[slope,add_apply,ContinuousLinearMap.flip_apply,map_sub]
  abel
abbrev Prolong (E:Type) [NACG E] [NSp ℝ E]:=
 E×(E→L[ℝ] E)
def lifted {E:Type}[NACG E] [NSp ℝ E]
  (F:E→E) (L:E×E→E→L[ℝ] E) (q:Prolong E):Prolong E:=
 (F q.1,L (q.1,q.1)∘L q.2)
def linearPart {E:Type}[NACG E] [NSp ℝ E]
  (A:E→L[ℝ] E):Prolong E→L[ℝ] Prolong E:=
 (A∘L .fst ℝ E _).prod (compL ℝ E E E A∘L .snd ℝ E _)
def bilinearPart {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] (B:E→L[ℝ] E→L[ℝ] E):
  Prolong E→L[ℝ] Prolong E→L[ℝ] Prolong E:=
 LinearMap.toContinuousLinearMap {
  toFun:=λ x↦((B x.1)∘L .fst ℝ E _).prod
   (compL ℝ E E E (B x.1+B.flip x.1)∘L .snd ℝ E _)
  map_add':=by
   intro x y
   ext<;>simp[add_apply]
   abel
  map_smul':=by
   intro r x
   ext<;>simp[smul_add]}
lemma liftedQ {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}
  (A:E→L[ℝ] E) (B:E→L[ℝ] E→L[ℝ] E) (hq:∀x:E,F x=F 0+A x+B x x)
  (x:Prolong E):lifted F (slope A B) x=lifted F (slope A B) 0+
   linearPart A x+bilinearPart B x x:=by
 apply Prod.ext
 ·exact hq x.1
 ·apply ContinuousLinearMap.ext
  intro y
  change(A+B x.1+B.flip x.1) (x.2 y)=
   ((A+B 0+B.flip 0) 0+A (x.2 y))+(B x.1+B.flip x.1) (x.2 y)
  simp[add_assoc]
def transport {E:Type}[NACG E] [NSp ℝ E]
  (L:E×E→E→L[ℝ] E) (φ:E→ℝ→E) (x:Prolong E) (t:ℝ):Prolong E:=
 (φ x.1 t,K L φ (x.1,x.1) t∘L x.2)
lemma Fam.transport_runs {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}{L:E×E→E→L[ℝ] E}
  {φ:E→ℝ→E}{U:Set E}(h:Fam F L φ U)
  (x:Prolong E) (hx:x.1∈U):
  Runs (lifted F L) (transport L φ x):=by
 intro t ht
 apply(h.runs _ hx t ht).prodMk
 apply(((h.eqn hx hx).2 t ht).clm_comp (dConst t x.2)).congr_deriv
 rw[comp_zero,addZ]
 rfl
lemma Fam.transport_init {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}{L:E×E→E→L[ℝ] E}
  {φ:E→ℝ→E}{U:Set E}(h:Fam F L φ U)
  (x:Prolong E) (hx:x.1∈U):transport L φ x 0=x:=by
 simp only[transport,h.init _ hx,(h.eqn hx hx).1]
 rfl
lemma raise {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}{L:E×E→E→L[ℝ] E}
  {φ:E→ℝ→E}{U:Set E}(h:Fam F L φ U) {n:ℕ}(hf:ContDiff ℝ n F)
  (hd:ContDiffOn ℝ n (uncurry (transport L φ)) ((U×ˢ univ)×ˢ Ioi 0)):
  ContDiffOn ℝ ((n:WithTop ℕ∞)+1) (uncurry φ) (U×ˢ Ioi 0):=by
 have d (z:E×ℝ) (hz:z∈U×ˢ Ioi (0:ℝ)):
   HFD (uncurry φ) (derivative F L φ z.1 z.2) z:=
  (h.strict hz.1 hz.2).hasFDerivAt
 rw[contDiffOn_succ_iff_fderiv_of_isOpen (h.domain.prod isOpen_Ioi)]
 refine⟨λ z hz↦(d z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
 let i:=λ z:E×ℝ↦((z.1,ContinuousLinearMap.id ℝ E),z.2)
 have hi:ContDiff ℝ n i:=
  (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
 have H:=hd.comp (s:=U×ˢ Ioi (0:ℝ)) hi.contDiffOn
  (show MapsTo i (U×ˢ Ioi (0:ℝ)) ((U×ˢ univ)×ˢ Ioi 0) from
   λ _ hz↦⟨⟨hz.1,trivial⟩,hz.2⟩)
 have hK:ContDiffOn ℝ n (λ z↦K L φ (z.1,z.1) z.2) (U×ˢ Ioi 0):=
  H.snd.congr (λ _ _↦rfl)
 have hφ:ContDiffOn ℝ n (uncurry φ) (U×ˢ Ioi 0):=H.fst
 have ht:ContDiffOn ℝ n (λ z↦F (φ z.1 z.2)) (U×ˢ Ioi 0):=hf.comp_contDiffOn hφ
 apply contDiffOn_clm_apply.mpr
 intro u
 apply((hK.clm_apply (contDiffOn_const (c:=u.1))).add
  ((contDiffOn_const (c:=u.2)).smul ht)).congr
 intro z hz
 rw[(d z hz).fderiv]
 rfl
lemma smooth {E:Type}[NACG E] [NSp ℝ E]
  [FinDim ℝ E] {F:E→E}{φ:E→ℝ→E}{U:Set E}
  (A:E→L[ℝ] E) (B:E→L[ℝ] E→L[ℝ] E) (hq:∀x:E,F x=F 0+A x+B x x)
  (ho:IsOpen U) (runs:∀x∈U,Runs F (φ x)) (init:∀x∈U,φ x 0=x):
  ContDiffOn ℝ ∞ (uncurry φ) (U×ˢ Ioi 0):=by
 rw[contDiffOn_infty]
 intro n
 induction n generalizing E with
 | zero=>
  rw[Nat.cast_zero,contDiffOn_zero]
  intro p hp
  have h:=quadratic_family A B hq ho runs init
  exact(cont (p:=p) h.field.locallyLipschitz ho runs
   (cOnId.congr init) hp.1 hp.2).continuousWithinAt
 | succ n ih=>
  rw[Nat.cast_succ]
  have h:=quadratic_family A B hq ho runs init
  apply raise h (quadratic A B hq)
  exact ih (linearPart A) (bilinearPart B) (liftedQ A B hq)
   (ho.prod isOpen_univ) (λ x hx↦h.transport_runs x hx.1)
   (λ x hx↦h.transport_init x hx.1)
end Bsn.Secant
end
section
namespace Bsn
open Function Set Filter Topology
open scoped ContDiff
namespace Coupled
open Sh.Witness
def linear (b:ℝ):E→L[ℝ] E:=
 LinearMap.toContinuousLinearMap {
  toFun:=λ x↦(0,(0,x.2.1.2.2,b*(1-b)*(x.1-x.2.1.2.1-x.2.1.1)-x.2.1.2.2),
   (x.2.2.2.1-b*x.2.2.1,x.2.2.2.2-(1-b)*x.2.2.2.1,-x.2.2.2.2))
  map_add':=by
   intro x y
   ext<;>simp<;>ring
  map_smul':=by
   intro r x
   ext<;>simp<;>ring}
def bilinear (b:ℝ):E→ₗ[ℝ] E→ₗ[ℝ] E:=
 LinearMap.mk₂ ℝ
  (λ x y:E↦((0,(x.2.1.2.1*y.2.1.1,0,0),(0,0,b*(1-b)*x.2.1.1*y.2.2.1)):E))
  (by intro x y z; ext<;>simp<;>ring)
  (by intro c x y; ext<;>simp<;>ring)
  (by intro x y z; ext<;>simp<;>ring)
  (by intro c x y; ext<;>simp<;>ring)
def quadratic (b:ℝ):E→L[ℝ] E→L[ℝ] E:=
 LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp (bilinear b))
lemma decompose (b:ℝ) (x:E):dyn b x=dyn b 0+linear b x+quadratic b x x:=by
 change dyn b x=dyn b 0+
  ((0,(0,x.2.1.2.2,b*(1-b)*(x.1-x.2.1.2.1-x.2.1.1)-x.2.1.2.2),
   (x.2.2.2.1-b*x.2.2.1,x.2.2.2.2-(1-b)*x.2.2.2.1,-x.2.2.2.2)):E)+
  ((0,(x.2.1.2.1*x.2.1.1,0,0),(0,0,b*(1-b)*x.2.1.1*x.2.2.1)):E)
 ext<;>simp[dyn,field,minor]
 ring
def allowed (b:ℝ):Set E:={q | 1<q.1∧PosS q.1 b q.2.1}
lemma allowed_open (b:ℝ):IsOpen (allowed b):=by
 have h₁:IsOpen {q:E | 1<q.1}:=isOpen_lt cConst cFst
 have h₂:IsOpen {q:E | 0<q.2.1.1}:=isOpen_lt cConst (by fun_prop)
 have h₃:IsOpen {q:E | 0<q.1-q.2.1.2.1}:=isOpen_lt cConst (by fun_prop)
 have h₄:IsOpen {q:E | 0<q.1-q.2.1.2.1-q.2.1.2.2/b}:=
  isOpen_lt cConst (by fun_prop)
 exact h₁.inter (h₂.inter (h₃.inter h₄))
def evolution (b:ℝ) (q:E) (t:ℝ):E:=
 (q.1,flow b q.1 q.2.1 t,transfer b q.1 q.2.1 t q.2.2)
lemma runs {b:ℝ}(hb:0<b) (hb':b<1) (q:E) (hq:q∈allowed b):
  Sh.Aug.Runs (dyn b) (evolution b q):=by
 have hf:=(flowEx hq.1 hb hb' hq.2).1
 exact λ t ht↦(dConst t q.1).prodMk
  ((hf t ht).prodMk (transferD hf q.2.2 ht))
lemma initial {b:ℝ}(hb:0<b) (hb':b<1) (q:E) (hq:q∈allowed b):
  evolution b q 0=q:=by
 obtain⟨hf,h₀⟩:=flowEx hq.1 hb hb' hq.2
 exact Prod.ext rfl (Prod.ext h₀ (transfer_zero hf q.2.2))
abbrev Q:=ℝ×St×ℝ
def admissible (b:ℝ):Set Q:={q | 1<q.1∧PosS q.1 b q.2.1∧0<q.2.2}
def insertVector (w:St) (q:Q):E×ℝ:=((q.1,q.2.1,w),q.2.2)
lemma admOpen (b:ℝ):IsOpen (admissible b):=by
 let f:=insertVector 0
 have hf:Cts f:=by unfold f insertVector; fun_prop
 have ho:=((allowed_open b).prod (isOpen_Ioi (a:=(0:ℝ)))).preimage hf
 change IsOpen {q:Q | (1<q.1∧PosS q.1 b q.2.1)∧0<q.2.2} at ho
 simpa only[admissible,and_assoc] using ho
lemma fixed_vector {b:ℝ}
  (h:ContDiffOn ℝ ∞ (uncurry (evolution b)) (allowed b×ˢ Ioi 0))
  (w:St):ContDiffOn ℝ ∞
   (λ q:Q↦(flow b q.1 q.2.1 q.2.2,transfer b q.1 q.2.1 q.2.2 w)) (admissible b):=by
 have hc:ContDiff ℝ ∞ (insertVector w):=by unfold insertVector; fun_prop
 exact(h.comp hc.contDiffOn (s:=admissible b) (λ _ hq↦⟨⟨hq.1,hq.2.1⟩,hq.2.2⟩)).snd
lemma physical {b:ℝ}
  (h:ContDiffOn ℝ ∞ (uncurry (evolution b)) (allowed b×ˢ Ioi 0)):
  ContDiffOn ℝ ∞ (λ q:Q↦flow b q.1 q.2.1 q.2.2) (admissible b):=
 (fixed_vector h 0).fst
lemma matrix {b:ℝ}
  (h:ContDiffOn ℝ ∞ (uncurry (evolution b)) (allowed b×ˢ Ioi 0)):
  ContDiffOn ℝ ∞ (λ q:Q↦transfer b q.1 q.2.1 q.2.2) (admissible b):=
 contDiffOn_clm_apply.mpr (λ w↦(fixed_vector h w).snd)
lemma regular {b:ℝ}(hb:0<b) (hb':b<1):
  ContDiffOn ℝ ∞ (uncurry (evolution b)) (allowed b×ˢ Ioi 0):=
 Secant.smooth (linear b) (quadratic b) (decompose b) (allowed_open b)
  (runs hb hb') (initial hb hb')
end Coupled
lemma smooth_flow {m b t:ℝ}{p:St}(hm:1<m) (hb:0<b) (hb':b<1)
  (hp:PosS m b p) (ht:0<t):
  CDAt ℝ ∞ (λ q:ℝ×St×ℝ↦flow b q.1 q.2.1 q.2.2) (m,p,t):=
 (Coupled.physical (Coupled.regular hb hb')).contDiffAt
  ((Coupled.admOpen b).mem_nhds ⟨hm,hp,ht⟩)
lemma smooth_transition {m b t:ℝ}{p:St}(hm:1<m) (hb:0<b) (hb':b<1)
  (hp:PosS m b p) (ht:0<t):
  CDAt ℝ ∞ (λ q:ℝ×St×ℝ↦transfer b q.1 q.2.1 q.2.2) (m,p,t):=
 (Coupled.matrix (Coupled.regular hb hb')).contDiffAt
  ((Coupled.admOpen b).mem_nhds ⟨hm,hp,ht⟩)
lemma smooth_eigenpair {m b t:ℝ}{p:St}(hm:1<m) (hb:0<b) (hb':b<1)
  (hp:PosS m b p) (ht:0<t):
  CDAt ℝ ∞ (λ q:ℝ×St×ℝ↦Perron.eig (transfer b q.1 q.2.1 q.2.2)) (m,p,t):=
 (Perron.smooth (trStrong hm hb hb' hp ht)).fun_comp
  (f:=λ q:ℝ×St×ℝ↦transfer b q.1 q.2.1 q.2.2) (m,p,t)
  (smooth_transition hm hb hb' hp ht)
end Bsn
end
section
namespace Bsn
open Set Function Filter Topology
structure FL (m b:ℝ) (p:St) (k T r:ℝ) (w:St) (f g:ℝ→St):Prop where
 fp:Per f T
 gp:∀t,g (t+T)=r•g t
 fwd:∀t,0≤t→f t=flow b m p (k*t)
 lift:∀t,0≤t→g t=transfer b m p (k*t) w
 df:∀t,HD f (k•field m b (f t)) t
 dg:∀t,HD g (k•minor b (f t).1 (g t)) t
 pos:∀t,0<(g t).1
 hr:0< r
lemma FL.shift {m b k T r:ℝ}{p w:St}{f g:ℝ→St}
  (h:FL m b p k T r w f g) (u:ℝ) (n:ℕ) (hu:0≤u+n*T):
  f u=flow b m p (k*(u+n*T))∧g u=(r^n)⁻¹•transfer b m p (k*(u+n*T)) w:=by
 have jump (j:ℕ):g (u+j*T)=r^j•g u:=by
  induction j with
  | zero=>simp
  | succ j ih=>
   rw[Nat.cast_succ,add_mul,oneM,←add_assoc,h.gp,ih,pow_succ',mul_smul]
 rw[←h.fwd _ hu,←h.lift _ hu,h.fp.nat_mul n u,jump,inv_smul_smul₀ (pow_ne_zero n h.hr.ne')]
 exact⟨rfl,rfl⟩
private lemma extend_physical {m b T:ℝ}{f:ℝ→St}(hf:Fwd m b f)
  (ht:0<T) (he:f T=f 0):
  ∃F:ℝ→St,Per F T∧(∀t,0≤t→F t=f t)∧
   ∀t,HD F (field m b (F t)) t:=by
 have per:∀t,0≤t→f (t+T)=f t:=
  (hf.shift ht.le).eq_on hf (by simpa using he)
 have jump (t:ℝ) (hs:0≤t) (k:ℕ):f (t+k*T)=f t:=by
  induction k with
  | zero=>simp
  | succ k ih=>
   rw[Nat.cast_succ,add_mul,oneM,←add_assoc,per _ (by positivity),ih]
 have ex (t:ℝ):∃n:ℕ,0<t+n*T:=by
  obtain⟨n,hn⟩:=exists_nat_gt (-t/T)
  exact⟨n,by linarith only[(divLt ht).mp hn]⟩
 choose n hn using ex
 let F:=λ t↦f (t+n t*T)
 have val (t:ℝ) (k:ℕ) (hs:0<t+k*T):F t=f (t+k*T):=by
  unfold F
  rw[←jump _ (hn t).le k,←jump _ hs.le (n t),addRC]
 refine⟨F,?_,λ t hs↦jump t hs (n t),?_⟩
 ·intro t
  rw[val (t+T) (n t) (by linarith only[hn t,ht]),addRC,per _ (hn t).le]
 intro t
 apply((hf _ (hn t).le).comp_add_const t (n t*T)).congr_of_eventuallyEq
 have hc:CtAt (λ u:ℝ↦u+n t*T) t:=by fun_prop
 filter_upwards[hc.eventually (ltNhd (hn t))] with u hu
 exact val u (n t) hu
private lemma extend_transfer {m b:ℝ}{p w:St}{F:ℝ→St}
  (hf:Fwd m b (flow b m p)) (he:∀t,0≤t→F t=flow b m p t)
  (hc:Cts (λ u↦(F u).1)) (s:ℝ) (hs:0≤s):
  transM b (λ u↦(F u).1) s w=transfer b m p s w:=by
 apply minor_eqOn (T:=s) hc (g:=λ u↦transfer b m p u w)
  (λ t _↦trD b hc w t) _
  ((tr0 b hc w).trans (transfer_zero hf w).symm) (rightIcc.mpr hs)
 intro t ht
 rw[he t ht.1]
 exact transferD hf w ht.1
lemma full_line {m b k T r:ℝ}{p w:St}(hm:1<m) (hb:0<b)
  (hb':b<1) (hp:PosS m b p) (hk:0<k) (ht:0<T)
  (he:flow b m p (k*T)=p) (hr:0< r) (hw:Perron.Pos w)
  (hw':transfer b m p (k*T) w=r•w):
  ∃f g:ℝ→St,FL m b p k T r w f g:=by
 have hT:=mulP hk ht
 obtain⟨hf,h₀⟩:=flowEx hm hb hb' hp
 obtain⟨F,pF,eF,dF⟩:=extend_physical hf hT (he.trans h₀.symm)
 let X:Fn:=λ t↦(F t).1
 have posX (t:ℝ):0<X t:=by
  obtain⟨n,hn⟩:=exists_nat_gt (-t/(k*T))
  have hu:0≤t+n*(k*T):=by linarith only[(divLt hT).mp hn]
  unfold X
  rw[←pF.nat_mul n t,eF _ hu]
  exact(hf.positive hb hb' (h₀.symm▸hp) _ hu).1
 have per:Per X (k*T):=λ t↦argEq Prod.fst (pF t)
 have hc:Cts X:=contIff.mpr λ t↦(dF t).continuousAt.fst
 let G:ℝ→St:=λ t↦transM b X t w
 have dG (t:ℝ):HD G (minor b (X t) (G t)) t:=trD b hc w t
 have eG (t:ℝ) (h:0≤t):G t=transfer b m p t w:=extend_transfer hf eF hc t h
 have hG:G 0=w:=tr0 b hc w
 have ret:G (k*T)=r•G 0:=by rw[eG _ hT.le,hG,hw']
 obtain⟨posG,pG⟩:=FloqP.extend hb hb' posX hc hT per hr G dG
  (by rw[hG]; exact hw.nonneg) (by rw[hG]; exact hw.ne_zero) ret
 refine⟨λ t↦F (k*t),λ t↦G (k*t),?_,?_,
  λ t hy↦eF _ (mulNN hk.le hy),λ t hy↦eG _ (mulNN hk.le hy),?_,?_,
  λ t↦(posG (k*t)).1,hr⟩
 ·intro t
  change F (k*(t+T))=F (k*t)
  rw[mul_add,pF]
 ·intro t
  rw[mul_add,pG]
 ·intro t
  apply((dF (k*t)).scomp t ((dId t).const_mul k)).congr_deriv
  rw[mul_one]
 intro t
 apply((dG (k*t)).scomp t ((dId t).const_mul k)).congr_deriv
 rw[mul_one]
end Bsn
end
section
namespace Bsn
open Function Set Filter Topology Physical
open scoped ContDiff
namespace ShFam
structure Data where
 b:ℝ
 M:Fn
 X:Fn
 a:Fn
 L:Fn
 hb:0<b
 hu:b≤1/2
 cm:CDAt ℝ ∞ M 0
 cx:CDAt ℝ ∞ X 0
 ca:CDAt ℝ ∞ a 0
 cl:CDAt ℝ ∞ L 0
 dx:HD X (-1) 0
 ha:0<a 0
 hz:∀ᶠ s in 𝓝 (0:ℝ),1<M s∧0<L s∧PosS (M s) b (X s,0,a s)∧
  flow b (M s) (X s,0,a s) (L s)=(X s,0,a s)
 hr:(Perron.eig (transfer b (M 0) (X 0,0,a 0) (L 0))).1=1
 c:Cy (M 0) b
 hi:c.state 0=(X 0,0,a 0)
 hT:Sh.fund c (L 0)
namespace Data
def p₀ (d:Data) (s:ℝ):St:=(d.X s,0,d.a s)
def k (d:Data) (s:ℝ):ℝ:=d.L s/d.L 0
def eig (d:Data) (s:ℝ):=Perron.eig (transfer d.b (d.M s) (d.p₀ s) (d.L s))
def R (d:Data) (s:ℝ):=(d.eig s).1
def w (d:Data) (s:ℝ):=(d.eig s).2
def admissible (d:Data) (s:ℝ):Prop:=
 1<d.M s∧0<d.L s∧PosS (d.M s) d.b (d.p₀ s)∧
  flow d.b (d.M s) (d.p₀ s) (d.L s)=d.p₀ s
lemma hb' (d:Data):d.b<1:=by linarith only[d.hu]
lemma pos (d:Data):0<d.L 0:=d.hT.1
lemma unit (d:Data):d.k 0=1:=div_self d.pos.ne'
lemma cp (d:Data):CDAt ℝ ∞ d.p₀ 0:=d.cx.prodMk (contDiffAt_const.prodMk d.ca)
lemma ck (d:Data):CDAt ℝ ∞ d.k 0:=d.cl.div_const _
lemma at_zero (d:Data):d.admissible 0:=d.hz.self_of_nhds
lemma ce (d:Data):CDAt ℝ ∞ d.eig 0:=by
 have h₀:=d.at_zero
 have hc:=smooth_eigenpair h₀.1 d.hb d.hb' h₀.2.2.1 h₀.2.1
 exact hc.fun_comp (f:=λ s↦(d.M s,d.p₀ s,d.L s)) 0
  (d.cm.prodMk (d.cp.prodMk d.cl))
abbrev Trace:=ℝ→ℝ→St
def Tracks (d:Data) (f g:Trace):Prop:=
 ∀ᶠ s in 𝓝 (0:ℝ),FL (d.M s) d.b (d.p₀ s) (d.k s) (d.L 0) (d.R s) (d.w s) (f s) (g s)
lemma traces (d:Data):∃f g:Trace,d.Tracks f g:=by
 have all (s:ℝ):∃f g:ℝ→St,d.admissible s→
   FL (d.M s) d.b (d.p₀ s) (d.k s) (d.L 0) (d.R s) (d.w s) f g:=by
  by_cases hs:d.admissible s
  ·obtain⟨hr,hw,_,he⟩:=Perron.eig_spec
    (trStrong hs.1 d.hb d.hb' hs.2.2.1 hs.2.1)
   have eq:d.k s*d.L 0=d.L s:=divMul _ d.pos.ne'
   obtain⟨f,g,hfg⟩:=full_line (r:=d.R s) (w:=d.w s) (k:=d.k s)
    hs.1 d.hb d.hb' hs.2.2.1 (divP hs.2.1 d.pos) d.pos
    (by rw[eq]; exact hs.2.2.2) hr hw (by rw[eq]; exact he)
   exact⟨f,g,λ _↦hfg⟩
  exact⟨0,0,λ h↦(hs h).elim⟩
 choose f g h using all
 exact⟨f,g,d.hz.mono λ s hs↦h s hs⟩
def PairSmooth (f g:Trace):Prop:=
 ∀ᶠ s in 𝓝 (0:ℝ),∀t:ℝ,CDAt ℝ 2 (uncurry f) (s,t)∧
  CDAt ℝ 2 (uncurry g) (s,t)
lemma grade:(2:WithTop ℕ∞)≤∞:=
 WithTop.coe_le_coe.mpr (show(2:ℕ∞)≤⊤ from le_top)
lemma smooth {d:Data}{f g:Trace}(hf:d.Tracks f g)
  :PairSmooth f g:=by
 have h:=Coupled.regular d.hb d.hb'
 have cm:CDAt ℝ 2 d.M 0:=d.cm.of_le grade
 have cp:CDAt ℝ 2 d.p₀ 0:=d.cp.of_le grade
 have ck:CDAt ℝ 2 d.k 0:=d.ck.of_le grade
 have ce:CDAt ℝ 2 d.eig 0:=d.ce.of_le grade
 filter_upwards[evEv.mpr hf,d.hz,cm.eventually (by simp),
  cp.eventually (by simp),ck.eventually (by simp),ce.eventually (by simp)]
  with s hnear hs m u k e
 intro t
 obtain⟨n,hn⟩:=exists_nat_gt (-t/d.L 0)
 have hpos:0<t+n*d.L 0:=by linarith only[(divLt d.pos).mp hn]
 let τ:=λ z:ℝ×ℝ↦z.2+n*d.L 0
 let j:=λ z:ℝ×ℝ↦(d.M z.1,d.p₀ z.1,d.k z.1*τ z)
 have ct:CDAt ℝ 2 τ (s,t):=by unfold τ; fun_prop
 have cj:CDAt ℝ 2 j (s,t):=
  (m.fun_comp (f:=Prod.fst) (s,t) contDiffAt_fst).prodMk
   ((u.fun_comp (f:=Prod.fst) (s,t) contDiffAt_fst).prodMk ((k.fun_comp (f:=Prod.fst) (s,t) contDiffAt_fst).mul ct))
 have hj:j (s,t)∈Coupled.admissible d.b:=
  ⟨hs.1,hs.2.2.1,mulP (divP hs.2.1 d.pos) hpos⟩
 have nh:=(Coupled.admOpen d.b).mem_nhds hj
 have cf:=(((Coupled.physical h).contDiffAt nh).of_le grade).fun_comp (f:=j) (s,t) cj
 have cg:=(((Coupled.matrix h).contDiffAt nh).of_le grade).fun_comp (f:=j) (s,t) cj
 have cr:CDAt ℝ 2 (λ z:ℝ×ℝ↦d.R z.1) (s,t):=e.fst.fun_comp (f:=Prod.fst) (s,t) contDiffAt_fst
 have cw:CDAt ℝ 2 (λ z:ℝ×ℝ↦d.w z.1) (s,t):=e.snd.fun_comp (f:=Prod.fst) (s,t) contDiffAt_fst
 have hpow:=(cr.pow n).inv (pow_ne_zero _ hnear.self_of_nhds.hr.ne')
 have near:∀ᶠ z in 𝓝 (s,t),
   f z.1 z.2=flow d.b (d.M z.1) (d.p₀ z.1) (d.k z.1*τ z)∧
   g z.1 z.2=(d.R z.1^n)⁻¹•transfer d.b (d.M z.1) (d.p₀ z.1) (d.k z.1*τ z) (d.w z.1):=by
  have hn':Tendsto Prod.fst (𝓝 (s,t)) (𝓝 s):=continuousAt_fst.tendsto
  filter_upwards[hn'.eventually hnear,ct.continuousAt.eventually (ltNhd hpos)] with z hz hp
  exact hz.shift z.2 n hp.le
 exact⟨cf.congr_of_eventuallyEq (near.mono λ _ hz↦hz.1),
  (hpow.smul (cg.clm_apply cw)).congr_of_eventuallyEq (near.mono λ _ hz↦hz.2)⟩
lemma reference {d:Data}{f g:Trace}(hf:d.Tracks f g) (t:ℝ):
  f 0 t=d.c.state t:=by
 obtain⟨n,hn⟩:=exists_nat_gt (-t/d.L 0)
 have hpos:0<t+n*d.L 0:=by linarith only[(divLt d.pos).mp hn]
 have hc:Per d.c.state (d.L 0):=by
  intro u
  obtain⟨x,v,a⟩:=d.hT.2.1 u
  exact Prod.ext x (Prod.ext v a)
 have hi:d.p₀ 0=d.c.state 0:=d.hi.symm
 rw[(hf.self_of_nhds.shift t n hpos.le).1,d.unit,oneM,hi,
  d.c.flow_eq d.at_zero.1 d.hb d.hb' hpos.le,hc.nat_mul n t]
lemma starts {d:Data}{f g:Trace}(hf:d.Tracks f g):
  ∀ᶠ s in 𝓝 (0:ℝ),f s 0=d.p₀ s:=by
 filter_upwards[hf,d.hz] with s hs hz
 rw[hs.fwd 0 leR,mulZ]
 exact(flowEx hz.1 d.hb d.hb' hz.2.2.1).2
def x (f:Trace):Surf:=λ z↦(f z.1 z.2).1
def v (f:Trace):Surf:=λ z↦(f z.1 z.2).2.1
def a₁ (f:Trace):Surf:=λ z↦(f z.1 z.2).2.2
lemma equations {d:Data}{f g:Trace}(hf:d.Tracks f g):
  ∀ᶠ s in 𝓝 (0:ℝ),∀t,
   HD (λ y↦x f (s,y)) (d.k s*(v f (s,t)*x f (s,t))) t∧
   HD (λ y↦v f (s,y)) (d.k s*a₁ f (s,t)) t∧
   HD (λ y↦a₁ f (s,y))
    (d.k s*acc d.b (d.M s) (x f (s,t)) (v f (s,t)) (a₁ f (s,t))) t∧
   HD (λ y↦x g (s,y)) (d.k s*(v g (s,t)-d.b*x g (s,t))) t∧
   HD (λ y↦v g (s,y)) (d.k s*(a₁ g (s,t)-(1-d.b)*v g (s,t))) t∧
   HD (λ y↦a₁ g (s,y)) (d.k s*(p d.b*x f (s,t)*x g (s,t)-a₁ g (s,t))) t:=by
 filter_upwards[hf] with s hs
 intro t
 have F:=(hs.df t).hasFDerivAt
 have G:=(hs.dg t).hasFDerivAt
 refine⟨F.fst.hasDerivAt.congr_deriv ?_,F.snd.fst.hasDerivAt.congr_deriv ?_,
  F.snd.snd.hasDerivAt.congr_deriv ?_,G.fst.hasDerivAt.congr_deriv ?_,
  G.snd.fst.hasDerivAt.congr_deriv ?_,G.snd.snd.hasDerivAt.congr_deriv ?_⟩<;>
  simp[x,v,a₁,field,minor,acc,p]
 left
 ring
lemma decrease {d:Data}{f g:Trace}(hf:d.Tracks f g):vary (x f) 0<0:=by
 have h:HD (λ s↦x f (s,0)) (-1) 0:=by
  apply d.dx.congr_of_eventuallyEq
  exact(starts hf).mono λ s he↦argEq Prod.fst he
 have hx:Smooth (x f):=λ t↦(((smooth hf).self_of_nhds t).1).fst
 rw[(hx.diff 0).unique h]
 norm_num
lemma v_zero {d:Data}{f g:Trace}(hf:d.Tracks f g):
  ∀ᶠ s in 𝓝 (0:ℝ),v f (s,0)=0:=
 (starts hf).mono λ _ hs↦argEq (λ z:St↦z.2.1) hs
lemma rising {d:Data}{f g:Trace}(hf:d.Tracks f g):0<a₁ f (0,0):=by
 simp only[a₁,(starts hf).self_of_nhds,p₀]
 exact d.ha
def family {d:Data}{f g:Trace}(hf:d.Tracks f g):Fam d.b d.M d.R where
 T:=d.L 0
 scale:=d.k
 e:=deriv d.k 0
 X:=x f
 v:=v f
 a:=a₁ f
 w:=x g
 n:=v g
 r:=a₁ g
 hb:=d.hb
 hb':=d.hb'
 posT:=d.pos
 unit:=d.unit
 dc:=(d.ck.differentiableAt (by simp)).hasDerivAt
 pos:=by
  intro t
  simp only[x,v,a₁,reference hf t,Cy.state]
  exact d.c.eqs.1 t
 posw:=hf.self_of_nhds.pos
 sX:=λ t↦((smooth hf).self_of_nhds t).1.fst
 sv:=λ t↦((smooth hf).self_of_nhds t).1.snd.fst
 sa:=λ t↦((smooth hf).self_of_nhds t).1.snd.snd
 sw:=λ t↦((smooth hf).self_of_nhds t).2.fst
 sn:=λ t↦((smooth hf).self_of_nhds t).2.snd.fst
 sr:=λ t↦((smooth hf).self_of_nhds t).2.snd.snd
 perX:=hf.mono λ _ hs t↦argEq Prod.fst (hs.fp t)
 perv:=hf.mono λ _ hs t↦argEq (λ z:St↦z.2.1) (hs.fp t)
 pera:=hf.mono λ _ hs t↦argEq (λ z:St↦z.2.2) (hs.fp t)
 perw:=hf.mono λ _ hs t↦argEq Prod.fst (hs.gp t)
 pern:=hf.mono λ _ hs t↦argEq (λ z:St↦z.2.1) (hs.gp t)
 perr:=hf.mono λ _ hs t↦argEq (λ z:St↦z.2.2) (hs.gp t)
 hX:=(equations hf).mono λ _ h t↦(h t).1
 hv:=(equations hf).mono λ _ h t↦(h t).2.1
 ha:=(equations hf).mono λ _ h t↦(h t).2.2.1
 hw:=(equations hf).mono λ _ h t↦(h t).2.2.2.1
 hn:=(equations hf).mono λ _ h t↦(h t).2.2.2.2.1
 hr:=(equations hf).mono λ _ h t↦(h t).2.2.2.2.2
 trough:=⟨0,(v_zero hf).self_of_nhds,rising hf,decrease hf⟩
lemma primitive {d:Data}{f g:Trace}(hf:d.Tracks f g):RoundNine.Primitive (family hf):=by
 intro s hs hper
 apply d.hT.2.2 s hs
 intro t
 have hp:x f (0,t+s)=x f (0,t)∧v f (0,t+s)=v f (0,t)∧
   a₁ f (0,t+s)=a₁ f (0,t):=hper t
 simpa only[x,v,a₁,reference hf,Cy.state] using hp
lemma adjoint {d:Data}{f g:Trace}(hf:d.Tracks f g):
  Nonempty (Orient.AdjF (family hf)):=by
 have h₁:(1:WithTop ℕ∞)≤∞:=WithTop.coe_le_coe.mpr (show(1:ℕ∞)≤⊤ from le_top)
 exact Orient.AdjFlow.forFamily (family hf) d.hu d.at_zero.1 d.hr
  d.ce.fst.continuousAt (d.cm.of_le h₁) (d.ck.of_le h₁)
  ((smooth hf).mono λ _ h t↦(h t).1.fst)
  ((smooth hf).mono λ _ h t↦(h t).1.snd.fst)
  ((smooth hf).mono λ _ h t↦(h t).1.snd.snd)
  (v_zero hf) (rising hf) (decrease hf)
end Data
end ShFam
lemma build_family {b:ℝ}(M X a L:Fn) (hb:0<b) (hb':b≤1/2)
  (cm:CDAt ℝ ∞ M 0) (cx:CDAt ℝ ∞ X 0) (ca:CDAt ℝ ∞ a 0)
  (cl:CDAt ℝ ∞ L 0) (dx:HD X (-1) 0) (ha:0<a 0)
  (hz:∀ᶠ s in 𝓝 (0:ℝ),1<M s∧0<L s∧PosS (M s) b (X s,0,a s)∧
   flow b (M s) (X s,0,a s) (L s)=(X s,0,a s))
  (hr:(Perron.eig (transfer b (M 0) (X 0,0,a 0) (L 0))).1=1)
  (c:Cy (M 0) b) (hi:c.state 0=(X 0,0,a 0)) (hT:Sh.fund c (L 0)):
  ∃f:Fam b M (λ s↦(Perron.eig (transfer b (M s) (X s,0,a s) (L s))).1),
   Nonempty (Orient.AdjF f)∧RoundNine.Primitive f:=by
 let d:ShFam.Data:=⟨b,M,X,a,L,hb,hb',cm,cx,ca,cl,dx,ha,hz,hr,c,hi,hT⟩
 obtain⟨f,g,hf⟩:=d.traces
 exact⟨ShFam.Data.family hf,ShFam.Data.adjoint hf,ShFam.Data.primitive hf⟩
end Bsn
end
section
namespace Bsn
open Set Filter Function Topology Metric
namespace Excl
private lemma barrier {g:ℝ→ℝ}{c T:ℝ}(hT:0≤T)
  (hg:CtOn g (Icc 0 T)) (h0:g 0≤c)
  (dec:∀s∈Icc 0 T,(∀t∈Ioo s T,c<g t)→g T≤g s):g T≤c:=by
 have hc:Cpct (Icc 0 T ∩ g ⁻¹' Iic c):=
  ccIcc.of_isClosed_subset
   (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
 obtain⟨s,⟨hs,hs'⟩,hmax⟩:=hc.exists_isMaxOn
  ⟨0,⟨leR,hT⟩,h0⟩ cId.continuousOn
 refine(dec s hs ?_).trans hs'
 intro t ht
 exact lt_of_not_ge λ h↦ht.1.not_ge (maxIff.mp hmax t
  ⟨⟨hs.1.trans ht.1.le,ht.2.le⟩,h⟩)
private lemma dec {g d:ℝ→ℝ}{s T:ℝ}(hs:s∈Icc 0 T)
  (hd:∀t,0≤t→HD g (d t) t) (hn:∀t∈Ioo s T,d t≤0):
  g T≤g s:=by
 have hc:CtOn g (Icc s T):=λ t ht↦
  (hd t (hs.1.trans ht.1)).continuousAt.continuousWithinAt
 have h:=antiOnD (f':=d) (cvxIcc s T) hc
  (λ t ht↦(hd t (hs.1.trans (intSub ht).1)).hasDerivWithinAt)
  (λ t ht↦hn t (by rwa[intIcc] at ht))
 exact h ⟨leR,hs.2⟩ ⟨hs.2,leR⟩ hs.2
private lemma components {m b:ℝ}{f:ℝ→St}(h:Fwd m b f)
  (t:ℝ) (ht:0≤t):
  HD (λ s↦(f s).1-m) ((f t).2.1*(f t).1) t∧
  HD (λ s↦(f s).2.1) (f t).2.2 t∧
  HD (λ s↦(f s).2.2) (b*(1-b)*(m-(f t).2.1-(f t).1)-(f t).2.2) t:=by
 have d:=(h t ht).hasFDerivAt
 refine⟨?_,?_,?_⟩
 ·apply(d.fst.hasDerivAt.sub_const m).congr_deriv
  simp[field]
 ·apply d.snd.fst.hasDerivAt.congr_deriv
  simp[field]
 ·apply d.snd.snd.hasDerivAt.congr_deriv
  simp[field]
private lemma reverse_order {m b:ℝ}{f:ℝ→St}(h:Fwd m b f)
  (hb:0<b) (hb':b<1) (hv:(f 0).2.1=0)
  (hp:∀t,0≤t→0<(f t).1) (T:ℝ) (hT:0≤T) (l:ℝ):
  min (l*((f T).1-m)) (min (l*((f T).2.2+b*(f T).2.1)) (-l*(f T).2.1))≤0:=by
 let P:=λ t↦l*((f t).1-m)
 let Q:=λ t↦l*((f t).2.2+b*(f t).2.1)
 let R:=λ t↦-l*(f t).2.1
 have dP (t:ℝ) (ht:0≤t):HD P (-(f t).1*R t) t:=by
  apply((components h t ht).1.const_mul l).congr_deriv
  unfold R
  ring
 have dQ (t:ℝ) (ht:0≤t):HD Q (-(1-b)*(b*P t+Q t)) t:=by
  obtain⟨_,dv,da⟩:=components h t ht
  apply((da.add (dv.const_mul b)).const_mul l).congr_deriv
  unfold Q P
  ring
 have dR (t:ℝ) (ht:0≤t):HD R (-(b*R t+Q t)) t:=by
  apply((components h t ht).2.1.const_mul (-l)).congr_deriv
  unfold Q R
  ring
 let g:=λ t↦min (P t) (min (Q t) (R t))
 have hc:CtOn g (Icc 0 T):=by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  exact(dP t ht.1).continuousAt.min
   ((dQ t ht.1).continuousAt.min (dR t ht.1).continuousAt)
 refine barrier (g:=g) (T:=T) hT hc ((min_le_of_right_le (minLeR _ _)).trans
  (show R 0≤0 by simp[R,hv])) ?_
 intro s hs hl
 have pos (t:ℝ) (ht:t∈Ioo s T):0<P t∧0<Q t∧0<R t:=by
  simpa only[g,lt_min_iff] using hl t ht
 apply min_le_min
 ·exact dec hs dP λ t ht↦mulNP
   (neg_nonpos.mpr (hp t (hs.1.trans ht.1.le)).le) (pos t ht).2.2.le
 apply min_le_min
 ·exact dec hs dQ λ t ht↦mulNP (neg_nonpos.mpr (subNN.mpr hb'.le))
   (addNN (mulNN hb.le (pos t ht).1.le) (pos t ht).2.1.le)
 ·exact dec hs dR λ t ht↦neg_nonpos.mpr
   (addNN (mulNN hb.le (pos t ht).2.2.le) (pos t ht).2.1.le)
def outside (b:ℝ) (z:St):Prop:=
 0≤z.1*z.2.1∨0≤(z.2.2+b*z.2.1)*z.2.1
private lemma outside_path {m b:ℝ}{f:ℝ→St}(h:Fwd m b f)
  (hb:0<b) (hb':b<1) (hv:(f 0).2.1=0)
  (hp:∀t,0≤t→0<(f t).1) (T:ℝ) (hT:0≤T):
  outside b (f T-(m,0,0)):=by
 simp only[outside,Prod.fst_sub,Prod.snd_sub,subZ]
 by_contra! bad
 have hlt:=reverse_order h hb hb' hv hp T hT (-(f T).2.1)
 apply hlt.not_gt
 rw[neg_neg,neg_mul,neg_mul,mulC (f T).2.1 ((f T).1-m),
  mulC (f T).2.1 ((f T).2.2+b*(f T).2.1)]
 have hv':(f T).2.1≠0:=λ he↦by simpa[he] using bad.1
 exact lt_min (neg_pos.mpr bad.1) (lt_min (neg_pos.mpr bad.2) (mul_self_pos.mpr hv'))
structure Root (m b:ℝ) where
 k:ℝ
 A:ℝ
 hk:1<k
 hA:0<A
 eqm:k*A=m
 eqk:k*(k-1)=b*(1-b)*(A-1)
lemma root {m b:ℝ}(hm:1<m) (hb:0<b) (hb':b<1):
  Nonempty (Root m b):=by
 let P:=λ u:ℝ↦u^2*(u-1)-b*(1-b)*(m-u)
 have cP:Cts P:=by unfold P; fun_prop
 have h1:P 1<0:=by
  simpa[P] using mulP (mulP hb (subP.mpr hb')) (subP.mpr hm)
 have h0:0<m:=one_pos.trans hm
 have h2:0<P m:=by
  simpa[P] using mulP (powP h0 2) (subP.mpr hm)
 obtain⟨k,hk,h⟩:=ivtIcc hm.le cP.continuousOn
  (show(0:ℝ)∈Icc (P 1) (P m) from⟨h1.le,h2.le⟩)
 have ht:1<k:=hk.1.lt_of_ne (λ he↦h1.ne (he.symm▸h))
 have hk0:0<k:=one_pos.trans ht
 refine⟨k,m/k,ht,divP h0 hk0,mulDiv m hk0.ne',?_⟩
 unfold P at h
 field_simp
 linarith only[h]
namespace Root
def D {m b:ℝ}(r:Root m b):=4*(b*(1-b))*r.A-(r.k-1)^2
def F {m b:ℝ}(r:Root m b) (z:St):=z.1+r.A*z.2.1
def G {m b:ℝ}(r:Root m b) (z:St):=r.k*z.2.1+z.2.2
def Q {m b:ℝ}(r:Root m b) (z:St):=2*(b*(1-b))*r.F z-(r.k-1)*r.G z
def E {m b:ℝ}(r:Root m b) (z:St):=(r.Q z)^2+r.D*(r.G z)^2
def N {m b:ℝ}(r:Root m b) (z:St):=4*(b*(1-b))*r.Q z*z.1*z.2.1
lemma posD {m b:ℝ}(r:Root m b) (hb:0<b) (hb':b<1):
  0< r.D:=by
 have h:0<(r.k-1)*(3*r.k+1):=
  mulP (subP.mpr r.hk) (by linarith only[r.hk])
 unfold D
 linarith only[h,r.eqk,mulP hb (subP.mpr hb')]
lemma coercive {m b:ℝ}(r:Root m b) (hb:0<b) (hb':b<1)
  {z:St}(hz:outside b z) (hn:z≠0):0< r.E z:=by
 by_contra! bad
 have hd:=r.posD hb hb'
 unfold E at bad
 have hg:r.G z=0:=by
  by_contra ne
  exact(add_pos_of_nonneg_of_pos (sqNN _) (mulP hd (sqPos ne))).not_ge bad
 simp only[hg,zero_pow (by decide:(2:ℕ)≠0),mulZ,addZ] at bad
 have hq:r.Q z=0:=by nlinarith only[bad]
 unfold Q at hq
 rw[hg,mulZ,subZ] at hq
 have hf:=(mulEq.mp hq).resolve_left (mulP (by norm_num:(0:ℝ)<2)
  (mulP hb (subP.mpr hb'))).ne'
 unfold F at hf
 unfold G at hg
 have hx:z.1=-r.A*z.2.1:=by linarith only[hf]
 have ha:z.2.2=-r.k*z.2.1:=by linarith only[hg]
 have hv:z.2.1=0:=by
  by_contra ne
  rcases hz with h|h
  ·rw[hx] at h
   linarith only[h,mulP r.hA (sqPos ne)]
  ·rw[ha] at h
   linarith only[h,mulP (subP.mpr (hb'.trans r.hk)) (sqPos ne)]
 exact hn (Prod.ext (by simp[hx,hv]) (Prod.ext hv (by simp[ha,hv])))
lemma cE {m b:ℝ}(r:Root m b):Cts r.E:=by unfold E Q F G; fun_prop
lemma cN {m b:ℝ}(r:Root m b):Cts r.N:=by unfold N Q F G; fun_prop
lemma smulE {m b:ℝ}(r:Root m b) (u:ℝ) (z:St):
  r.E (u•z)=u^2*r.E z:=by
 have hg:r.G (u•z)=u*r.G z:=by
  simp only[G,Prod.smul_fst,Prod.smul_snd,smEq]
  ring
 have hq:r.Q (u•z)=u*r.Q z:=by
  simp only[Q,hg,F,Prod.smul_fst,Prod.smul_snd,smEq]
  ring
 rw[E,E,hg,hq]
 ring
lemma smulN {m b:ℝ}(r:Root m b) (u:ℝ) (z:St):
  r.N (u•z)=u^3*r.N z:=by
 simp only[N,Q,G,F,Prod.smul_fst,Prod.smul_snd,smEq]
 ring
lemma rate {m b:ℝ}(r:Root m b) {f:ℝ→St}
  (h:Fwd m b f) (t:ℝ) (ht:0≤t):
  let z:=λ s↦f s-(m,0,0)
  HD (λ s↦r.E (z s)) ((r.k-1)*r.E (z t)+r.N (z t)) t:=by
 let z:=λ s↦f s-(m,0,0)
 obtain⟨dx,dv,da⟩:=components h t ht
 have df:HD (λ s↦r.F (z s))
   (r.A*r.G (z t)+(z t).1*(z t).2.1) t:=by
  simp only[z,F,G,Prod.fst_sub,Prod.snd_sub,subZ]
  apply(dx.add (dv.const_mul r.A)).congr_deriv
  linear_combination-(f t).2.1*r.eqm
 have dg:HD (λ s↦r.G (z s))
   ((r.k-1)*r.G (z t)-b*(1-b)*r.F (z t)) t:=by
  simp only[z,F,G,Prod.fst_sub,Prod.snd_sub,subZ]
  apply((dv.const_mul r.k).add da).congr_deriv
  linear_combination-(f t).2.1*r.eqk
 have dq:=(df.const_mul (2*(b*(1-b)))).sub (dg.const_mul (r.k-1))
 apply((dq.pow 2).add ((dg.pow 2).const_mul r.D)).congr_deriv
 change _=(r.k-1)*r.E (z t)+r.N (z t)
 simp only[E,N,D,Q,Pi.sub_apply]
 norm_num
 ring
private lemma sphere_bounds {m b:ℝ}(r:Root m b) (hb:0<b) (hb':b<1):
  ∃c K:ℝ,0<c∧0<K∧
   ∀z:St,outside b z→‖z‖=1→c≤r.E z∧-K≤r.N z:=by
 have hc:IsClosed {z:St | outside b z}:=by
  apply IsClosed.union
  ·exact closedLe cConst (cFst.mul cSnd.fst)
  ·exact closedLe cConst
    ((cSnd.snd.add (cConst.mul cSnd.fst)).mul cSnd.fst)
 let S:=sphere (0:St) 1 ∩ {z:St | outside b z}
 have hs:Cpct S:=(isCompact_sphere (0:St) 1).inter_right hc
 have hn:S.Nonempty:=by
  refine⟨(1,0,0),?_,Or.inl ?_⟩
  ·simp[Prod.norm_def]
  ·simp
 obtain⟨z,⟨hz,hz'⟩,hm⟩:=hs.exists_isMinOn hn r.cE.continuousOn
 obtain⟨B,hB⟩:=hs.exists_bound_of_continuousOn r.cN.continuousOn
 refine⟨r.E z,max 1 B,r.coercive hb hb' hz' ?_,lt_max_of_lt_left one_pos,?_⟩
 ·intro e
  simp[e] at hz
 intro u hu hu'
 have h:u∈S:=⟨by simpa[mem_sphere] using hu',hu⟩
 have he:|r.N u|≤max 1 B:=(hB u h).trans (leMaxR _ _)
 exact⟨minIff.mp hm u h,(abs_le.mp he).1⟩
lemma threshold {m b:ℝ}(r:Root m b) (hb:0<b) (hb':b<1):
  ∃a:ℝ,0<a∧∀z:St,outside b z→ r.E z<a→
   0≤(r.k-1)*r.E z+r.N z:=by
 obtain⟨c,K,hc,hK,bounds⟩:=r.sphere_bounds hb hb'
 let δ:=(r.k-1)*c/K
 have hd:0< r.k-1:=subP.mpr r.hk
 have hδ:0<δ:=divP (mulP hd hc) hK
 refine⟨δ^2*c,by positivity,?_⟩
 intro z hz hs
 by_cases h:z=0
 ·simp[E,N,Q,G,F,h]
 let u:=‖z‖⁻¹•z
 have hu:‖u‖=1:=by
  rw[show u=‖z‖⁻¹•z from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos
   (inv_pos.mpr (norm_pos_iff.mpr h)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
 have ho:outside b u:=by
  simp only[u,outside,Prod.smul_fst,Prod.smul_snd,smEq]
  rcases hz with h₁|h₂
  ·left
   linarith only[mulNN (sqNN ‖z‖⁻¹) h₁]
  ·right
   linarith only[mulNN (sqNN ‖z‖⁻¹) h₂]
 obtain⟨he,hn⟩:=bounds u ho hu
 have heq:‖z‖•u=z:=smul_inv_smul₀ (norm_ne_zero_iff.mpr h) z
 have hE:=r.smulE ‖z‖ u
 have hN:=r.smulN ‖z‖ u
 rw[heq] at hE hN
 rw[hE] at hs
 have hlt:‖z‖<δ:=by
  by_contra! ge
  exact hs.not_ge (mulLe (powLeL hδ.le ge 2) he hc.le (sqNN _))
 have upper:=(ltDiv hK).mp hlt
 have hl:0≤(r.k-1)*r.E u+‖z‖*r.N u:=by
  linarith only[upper,mulLeL he hd.le,
   mulLeL hn (norm_nonneg z)]
 rw[hE,hN]
 linarith only[mulNN (sqNN ‖z‖) hl]
end Root
end Excl
open Excl in
lemma Fwd.separated {m b:ℝ}{f:ℝ→St}(h:Fwd m b f)
  (hm:1<m) (hb:0<b) (hb':b<1) (hv:(f 0).2.1=0)
  (hx:m<(f 0).1) (hp:∀t,0≤t→0<(f t).1):
  ∃δ:ℝ,0<δ∧∀t,0≤t→δ≤dist (f t) (m,0,0):=by
 obtain⟨r⟩:=root hm hb hb'
 obtain⟨a,ha,hs⟩:=r.threshold hb hb'
 let z:=λ t↦f t-(m,0,0)
 have out (t:ℝ) (ht:0≤t):outside b (z t):=outside_path h hb hb' hv hp t ht
 have hz:z 0≠0:=λ e↦hx.ne ((argEq Prod.fst (subEq.mp e)).symm)
 let d:=min a (r.E (z 0))
 have hd:0<d:=lt_min ha (r.coercive hb hb' (out 0 leR) hz)
 let g:=λ t↦-r.E (z t)
 have dg (t:ℝ) (ht:0≤t):
   HD g (-((r.k-1)*r.E (z t)+r.N (z t))) t:=(r.rate h t ht).neg
 have bound (T:ℝ) (hT:0≤T):d≤r.E (z T):=by
  have hc:CtOn g (Icc 0 T):=λ t ht↦
   (dg t ht.1).continuousAt.continuousWithinAt
  apply le_of_neg_le_neg
  refine barrier (g:=g) (T:=T) hT hc (neg_le_neg (minLeR _ _)) ?_
  intro s hst hl
  apply dec hst dg
  intro t ht
  exact neg_nonpos.mpr (hs (z t) (out t (hst.1.trans ht.1.le))
   ((neg_lt_neg_iff.mp (hl t ht)).trans_le (min_le_left _ _)))
 have hzero:r.E 0=0:=by simp[Root.E,Root.Q,Root.G,Root.F]
 obtain⟨δ,hδ,hsmall⟩:=Metric.continuousAt_iff.mp (r.cE.continuousAt (x:=0)) d hd
 refine⟨δ,hδ,λ t ht↦leNot λ small↦?_⟩
 rw[dist_eq_norm] at small
 have he:=hsmall (x:=z t) (by rwa[distZ])
 rw[hzero,Real.dist_eq,subZ] at he
 exact(bound t ht).not_gt ((le_abs_self _).trans_lt he)
end Bsn
end
section
namespace Bsn.ExtS
open Set Filter Function Topology Real
def VarT (b T:ℝ) (X:Fn) (u:ℝ→St):Prop:=
 ∀t∈Icc 0 T,HD (λ s↦(u s).1) (u t).2.1 t∧
  HD (λ s↦(u s).2.1) (u t).2.2 t∧
  HD (λ s↦(u s).2.2)
   (-b*(1-b)*(X t*(u t).1+(u t).2.1)-(u t).2.2) t
def Compound (b T:ℝ) (X:Fn) (w:ℝ→St):Prop:=
 ∀t∈Icc 0 T,HD (λ s↦(w s).1) ((w t).2.1-b*(w t).1) t∧
  HD (λ s↦(w s).2.1) ((w t).2.2-(1-b)*(w t).2.1) t∧
  HD (λ s↦(w s).2.2) (b*(1-b)*X t*(w t).1-(w t).2.2) t
def wedge (b:ℝ) (u v:St):St:=
 (u.1*v.2.1-u.2.1*v.1,
  u.1*v.2.2-u.2.2*v.1+b*(u.1*v.2.1-u.2.1*v.1),
  u.2.1*v.2.2-u.2.2*v.2.1)
lemma wedge_solves {b T:ℝ}{X:Fn}{u v:ℝ→St}
  (hu:VarT b T X u) (hv:VarT b T X v):
  Compound b T X (λ t↦wedge b (u t) (v t)):=by
 intro t ht
 obtain⟨du,dv,dw⟩:=hu t ht
 obtain⟨dx,dy,dz⟩:=hv t ht
 have d:=(du.mul dy).sub (dv.mul dx)
 refine⟨?_,?_,?_⟩
 ·apply d.congr_deriv
  simp only[wedge]
  ring
 ·apply(((du.mul dz).sub (dw.mul dx)).add (d.const_mul b)).congr_deriv
  simp only[wedge]
  ring
 ·apply((dv.mul dz).sub (dw.mul dy)).congr_deriv
  simp only[wedge]
  ring
def pair (b:ℝ) (w u:St):ℝ:=
 w.1*u.2.2-(w.2.1-b*w.1)*u.2.1+w.2.2*u.1
lemma liouville {b T:ℝ}{X:Fn}{w u:ℝ→St}
  (ht:0<T) (hw:Compound b T X w) (hu:VarT b T X u):
  pair b (w T) (u T)=exp (-T)*pair b (w 0) (u 0):=by
 let f:=λ t↦exp t*pair b (w t) (u t)
 have diff (t:ℝ) (h:t∈Icc 0 T):HD f 0 t:=by
  obtain⟨dx,dy,dz⟩:=hw t h
  obtain⟨da,db,dc⟩:=hu t h
  apply((hasDerivAt_exp t).mul (((dx.mul dc).sub
   ((dy.sub (dx.const_mul b)).mul db)).add (dz.mul da))).congr_deriv
  simp only[Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
  ring
 have eq:=intFTC
  (a:=0) (b:=T) (f':=λ _↦(0:ℝ)) (f:=f)
  (λ t h↦diff t (by rwa[uIcc_of_le ht.le] at h))
  (cConst.intervalIntegrable _ _)
 simp only[intZ,f,expZ,oneM] at eq
 rw[exp_neg,←subEq.mp eq.symm,inv_mul_cancel_left₀ (expP _).ne']
def tanV {m b:ℝ}(c:Cy m b) (t:ℝ):St:=
 (c.v t,c.a t,b*(1-b)*(m-c.v t-c.x t)-c.a t)
lemma tanSol {m b T:ℝ}(c:Cy m b):
  VarT b T c.x (tanV c):=by
 intro t _
 obtain⟨dx,dv,da⟩:=c.eqs.2.1 t
 refine⟨dv,da.congr_deriv ?_,?_⟩
 ·simp only[tanV]
  ring
 ·apply((((dv.const_sub m).sub dx).const_mul (b*(1-b))).sub da).congr_deriv
  simp only[tanV]
  ring
lemma gap {m b T r:ℝ}{c:Cy m b}(hb:0<b) (hb':b≤1/2)
  (ht:0<T) (w:HG.Minors b T r c.x):
  0< r∧exp (-T)< r∧exp (-T)< r^2:=by
 have hr (t:ℝ):0<w.r t:=by
  by_contra! hn
  have eq:=leAnti hn (w.pos t).2.2
  have low:LMin w.r t:=Eventually.of_forall
   (λ s↦eq.trans_le (w.pos s).2.2)
  have h:=low.hasDerivAt_eq_zero (w.eqs t).2.2
  rw[eq,subZ] at h
  have hc:0<1-b:=by linarith only[hb']
  exact(mulP (mulP (mulP hb hc) (c.eqs.1 t).1) (w.pos t).1).ne' h
 have hn (t:ℝ):0<w.n t:=by
  by_contra! hl
  have eq:=leAnti hl (w.pos t).2.1
  have low:LMin w.n t:=Eventually.of_forall
   (λ s↦eq.trans_le (w.pos s).2.1)
  have h:=low.hasDerivAt_eq_zero (w.eqs t).2.1
  rw[eq,mulZ,subZ] at h
  exact(hr t).ne' h
 have mono:StrictMono (λ t↦exp (b*t)*w.x t):=by
  apply strictMono_of_deriv_pos
  intro t
  have d:HD (λ t↦exp (b*t)*w.x t) (exp (b*t)*w.n t) t:=by
   apply((((dId t).const_mul b).exp).mul (w.eqs t).1).congr_deriv
   ring
  rw[d.deriv]
  exact mulP (expP _) (hn t)
 have h:=mono ht
 have he:=(w.per 0).1
 rw[zeroAdd] at he
 simp only[he,mulZ,expZ,oneM,←mulA] at h
 have hl:exp (-(b*T))< r:=by
  rw[exp_neg,inv_lt_iff_one_lt_mul₀ (expP _)]
  exact(mul_lt_mul_iff_left₀ (w.pos 0).1).mp (by rw[oneM,mulC r]; exact h)
 have hbT:=mulLeR hb' ht.le
 refine⟨(expP _).trans hl,(expLe.mpr (by linarith only[hbT,ht])).trans_lt hl,?_⟩
 calc
  exp (-T)≤exp (-(b*T)+-(b*T)):=
   expLe.mpr (by linarith only[hbT])
  _=exp (-(b*T))^2:=by rw[expAdd,sq]
  _< r^2:=pow_lt_pow_left₀ hl (expP _).le (by decide)
def projV (a g:ℝ) (u:St):=u.2.2-g/a*u.2.1
lemma det_identity (b a g:ℝ) (ha:a≠0) (u v:St):
  pair b (wedge b u v) (0,a,g)=
   -a*(u.1*projV a g v-v.1*projV a g u):=by
 simp only[pair,wedge,projV]
 field_simp
 ring
lemma det {m b T:ℝ}{c:Cy m b}(hT:Sh.fund c T)
  (hv:c.v 0=0) (ha:c.a 0≠0)
  {u v:ℝ→St}(hu:VarT b T c.x u) (hw:VarT b T c.x v)
  (u₀:u 0=(1,0,0)) (v₀:v 0=(0,0,1)):
  let z:=projV (c.a 0) (tanV c 0).2.2
  (u T).1*z (v T)-(v T).1*z (u T)=exp (-T):=by
 intro z
 have per:tanV c T=tanV c 0:=by
  obtain⟨x,y,w⟩:=hT.2.1 0
  rw[zeroAdd] at x y w
  simp only[tanV,x,y,w]
 have ini:tanV c 0=(0,c.a 0,(tanV c 0).2.2):=by
  simp only[tanV,hv]
 have h:=liouville hT.1 (wedge_solves hu hw) (tanSol c)
 rw[per,ini,det_identity _ _ _ ha,det_identity _ _ _ ha,u₀,v₀] at h
 apply mul_left_cancel₀ (neg_ne_zero.mpr ha)
 apply h.trans
 simp only[projV]
 ring
lemma charEq {a d p q δ x z r:ℝ}(hδ:0<δ)
  (hdet:a*d-p*q=δ) (hx:0<x)
  (h₁:r*(x*q+z*a)=δ*z) (h₂:r*(x*d+z*p)=δ*x):
  r^2-(a+d)*r+(a*d-p*q)=0:=by
 apply(mulEq.mp (show(δ*x)*(r^2-(a+d)*r+(a*d-p*q))=0 from ?_)).resolve_left
  (mulP hδ hx).ne'
 linear_combination (r*a-δ)*h₂-r*p*h₁+(δ-r^2)*x*hdet
lemma root {m b T r:ℝ}{c:Cy m b}(hT:Sh.fund c T)
  (hv:c.v 0=0) (ha:c.a 0≠0)
  {u v:ℝ→St}(hu:VarT b T c.x u) (hw:VarT b T c.x v)
  (u₀:u 0=(1,0,0)) (v₀:v 0=(0,0,1))
  (w:HG.Minors b T r c.x) (hr:exp (-T)< r):
  let z:=projV (c.a 0) (tanV c 0).2.2
  r^2-((u T).1+z (v T))*r+((u T).1*z (v T)-(v T).1*z (u T))=0:=by
 intro z
 let W:ℝ→St:=λ t↦(w.x t,w.n t,w.r t)
 have comp:Compound b T c.x W:=λ t _↦w.eqs t
 have fp (y:ℝ→St) (hy:VarT b T c.x y):
   r*pair b (W 0) (y T)=exp (-T)*pair b (W 0) (y 0):=by
  obtain⟨x,n,z'⟩:=w.per 0
  rw[zeroAdd] at x n z'
  rw[←liouville hT.1 comp hy]
  simp only[pair,W,x,n,z']
  ring
 have tan:=fp _ (tanSol c)
 have per:tanV c T=tanV c 0:=by
  obtain⟨x,y,h⟩:=hT.2.1 0
  rw[zeroAdd] at x y h
  simp only[tanV,x,y,h]
 rw[per] at tan
 have zero:pair b (W 0) (tanV c 0)=0:=by
  exact(mulEq.mp (by rw[sub_mul,subEq]; exact tan:
   (r-exp (-T))*pair b (W 0) (tanV c 0)=0)).resolve_left (subP.mpr hr).ne'
 have proj (y:St):pair b (W 0) y=w.x 0*z y+w.r 0*y.1:=by
  have ini:tanV c 0=(0,c.a 0,(tanV c 0).2.2):=by
   simp only[tanV,hv]
  rw[ini] at zero
  simp only[pair,W,projV,z] at zero⊢
  field_simp
  linear_combination y.2.1*zero
 apply charEq (expP _) (det hT hv ha hu hw u₀ v₀) (w.pos 0).1 (z:=w.r 0)
 ·rw[←proj,fp _ hu,u₀]
  simp[pair,W]
 ·rw[←proj,fp _ hw,v₀]
  simp[pair,W]
def basis (x a g:ℝ) (hx:x≠0) (ha:a≠0):St ≃L[ℝ] Sec×ℝ:=
 LinearEquiv.toContinuousLinearEquiv ({
  toFun:=λ u↦((u.1/x,projV a g u),u.2.1/a)
  invFun:=λ y↦(x*y.1.1,a*y.2,y.1.2+g*y.2)
  map_add':=by
   intro u v
   simp only[projV,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
   exact⟨⟨add_div _ _ _,by ring⟩,add_div _ _ _⟩
  map_smul':=by
   intro t u
   simp[projV]
   constructor
   ·constructor<;>ring
   ·ring
  left_inv:=by
   intro u
   apply Prod.ext
   ·exact mulDiv _ hx
   ·apply Prod.ext
    ·exact mulDiv _ ha
    ·simp only[projV]
     ring
  right_inv:=by
   intro y
   apply Prod.ext
   ·apply Prod.ext
    ·exact mulDivL _ hx
    ·simp only[projV]
     field_simp
     ring
   ·exact mulDivL _ ha
 }:St ≃ₗ[ℝ] Sec×ℝ)
def lift (x:ℝ) (u:St):St:=(x*u.1,u.2.1,u.2.2)
structure Jet {m b:ℝ}(c:Cy m b) (T:ℝ) where
 φ:St×ℝ→St
 solves:∀ᶠ p in 𝓝 (c.state 0),
  Fwd m b (λ t↦φ (p,t))∧φ (p,0)=p
 D:St×ℝ→L[ℝ] St
 deriv:HSFD φ D (c.state 0,T)
 u:ℝ→St
 v:ℝ→St
 hu:VarT b T c.x u
 hv:VarT b T c.x v
 u₀:u 0=(1,0,0)
 v₀:v 0=(0,0,1)
 uT:D ((c.x 0,0,0),0)=lift (c.x 0) (u T)
 vT:D ((0,0,1),0)=lift (c.x 0) (v T)
lemma spectral_at {m b T r:ℝ}{c:Cy m b}(hb:0<b) (hb':b≤1/2)
  (hT:Sh.fund c T)
  (hv:c.v 0=0) (ha:c.a 0≠0)
  (w:HG.Minors b T r c.x) (j:Jet c T):
  ∃s:SJet c r,s.T=T∧s.A*s.D₀-s.B*s.C=exp (-T)∧
   s.φ=j.φ∧s.D=j.D∧
   s.e=basis (c.x 0) (c.a 0) (tanV c 0).2.2 (c.eqs.1 0).1.ne' ha:=by
 let g:=(tanV c 0).2.2
 let z:=projV (c.a 0) g
 have hx:=(c.eqs.1 0).1.ne'
 let e:=basis (c.x 0) (c.a 0) g hx ha
 have dt:=det hT hv ha j.hu j.hv j.u₀ j.v₀
 obtain⟨hr,hd,hs⟩:=gap hb hb' hT.1 w
 have char:=root hT hv ha j.hu j.hv j.u₀ j.v₀ w hd
 refine⟨⟨T,hT.1,?_,j.φ,j.solves,j.D,j.deriv,e,?_,(j.u T).1,(j.v T).1,
  z (j.u T),z (j.v T),?_,hr,dt.symm▸expP _,char,?_⟩,rfl,dt,rfl,rfl,rfl⟩
 ·simpa only[Cy.state,Prod.mk.injEq,zeroAdd] using hT.2.1 0
 ·change((c.v 0*c.x 0/c.x 0,
    (tanV c 0).2.2-g/c.a 0*c.a 0),c.a 0/c.a 0)=((0,0),1)
  rw[hv,zero_mul,zeroDiv,divMul _ ha,div_self ha]
  exact Prod.ext (Prod.ext rfl (sub_self g)) rfl
 ·intro y
  have h:(e.symm (y,0),(0:ℝ))=
    y.1•(((c.x 0,0,0),0):St×ℝ)+y.2•(((0,0,1),0):St×ℝ):=by
   change(((c.x 0*y.1,c.a 0*0,y.2+g*0),(0:ℝ)):St×ℝ)=_
   simp[mulC]
  rw[h,map_add,mapSm,mapSm,j.uT,j.vT,map_add,mapSm,mapSm]
  have h₁ (u:St):(e (lift (c.x 0) u)).1=(u.1,z u):=
   Prod.ext (mulDivL _ hx) rfl
  simp only[Prod.fst_add,Prod.smul_fst,h₁,Trv.block]
  simp[mulC]
 ·apply(mul_lt_mul_iff_left₀ hr).mp
  dsimp only[z,g] at dt char⊢
  linarith only[char,dt,hs]
lemma at_crest {m b:ℝ}(c:Cy m b) (hb:0<b) (hb':b<1):
  ∃d:Cy m b,d.v 0=0∧m<d.x 0∧range d.state=range c.state:=by
 obtain⟨p,hp,s,hs⟩:=c.meets_plane hb hb'
 simp only[Cy.state,start,Prod.mk.injEq] at hs
 obtain⟨hx,hv,_⟩:=hs
 let X:=λ t↦c.x (t+s)
 let v:=λ t↦c.v (t+s)
 let a:=λ t↦c.a (t+s)
 have eq:SC m b b 1 (1-b) X v a:=by
  obtain⟨pos,der,⟨T,hT,per⟩,i,j,h⟩:=c.eqs
  refine⟨λ t↦pos (t+s),?_,⟨T,hT,?_⟩,i-s,j-s,?_⟩
  ·intro t
   obtain⟨x,y,z⟩:=der (t+s)
   exact⟨x.comp_add_const _ _,y.comp_add_const _ _,z.comp_add_const _ _⟩
  ·intro t
   simp only[X,v,a,addRC t T s]
   exact per (t+s)
  ·simpa only[X,v,a,subAdd] using h
 let d:Cy m b:=⟨X,v,a,eq⟩
 refine⟨d,?_,?_,?_⟩
 ·change c.v (0+s)=0
  rw[zeroAdd,hv]
 ·change m<c.x (0+s)
  rw[zeroAdd,hx]
  exact hp.1
 ·ext q
  constructor
  ·rintro⟨t,rfl⟩
   exact⟨t+s,rfl⟩
  ·rintro⟨t,rfl⟩
   exact⟨t-s,show c.state (t-s+s)=_ by rw[subAdd]⟩
lemma stability {m b:ℝ}(hm:1<m) (hb:0<b) (hb':b≤1/2)
  (multipliers:∀(c:Cy m b) (T:ℝ),Sh.fund c T→
   ∃r:ℝ,Nonempty (HG.Minors b T r c.x))
  (smooth:∀(c:Cy m b) (T:ℝ),Sh.fund c T→
   c.v 0=0→m<c.x 0→Nonempty (Jet c T))
  (c:Cy m b):∃r:ℝ,RoundNine.cycles b m r∧(r<1→Attracts c):=by
 have hb1:b<1:=by linarith only[hb']
 obtain⟨d,hv,hx,he⟩:=at_crest c hb hb1
 obtain⟨T,ht,p,l⟩:=Cone.exists_least hm hb hb1 d.eqs
 have hT:Sh.fund d T:=⟨ht,p,l⟩
 obtain⟨r,⟨w⟩⟩:=multipliers d T hT
 obtain⟨j⟩:=smooth d T hT hv hx
 have ha:=((Cone.crest hm hb hb1 d.eqs hv).resolve_left (λ h↦hx.not_ge h.1.le)).2
 obtain⟨s,_⟩:=spectral_at hb hb' hT hv ha.ne w j
 obtain⟨f⟩:=s.toFlowJet
 obtain⟨ch⟩:=f.chart
 refine⟨r,⟨d,T,hT,⟨w⟩⟩,λ hr↦?_⟩
 have ad:=ch.attracts hr
 unfold Attracts Tends at ad⊢
 rwa[he] at ad
end Bsn.ExtS
end
section
namespace Bsn.PhFlow
open Set Function Topology Filter
abbrev Input:=ℝ×St
def domain (b:ℝ):Set Input:={q | 1<q.1∧PosS q.1 b q.2}
lemma domain_open (b:ℝ):IsOpen (domain b):=by
 unfold domain PosS
 simp only[ofPred_and]
 repeat' apply IsOpen.inter
 all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
lemma inside {m b:ℝ}(hm:1<m) (hb:0<b) (c:Cy m b):
  (m,c.state 0)∈domain b:=by
 obtain⟨x,v,a⟩:=c.eqs.1 0
 exact⟨hm,x,subP.mpr v,subP.mpr ((divLt hb).mpr (by rw[mulC]; exact a))⟩
def endSt (b:ℝ) (z:Input×ℝ):St:=flow b z.1.1 z.1.2 z.2
def φ (b:ℝ) (q:Input) (t:ℝ):Input:=(q.1,flow b q.1 q.2 t)
def F (b:ℝ) (q:Input):Input:=(0,field q.1 b q.2)
def sec (b:ℝ) (q:Input×Input) (u:Input):Input:=
 (0,q.1.2.2.1*u.2.1+q.2.2.1*u.2.2.1,u.2.2.2,
  b*(1-b)*(u.1-u.2.2.1-u.2.1)-u.2.2.2)
def L (b:ℝ) (q:Input×Input):Input→L[ℝ] Input:=
 LinearMap.toContinuousLinearMap {
  toFun:=sec b q
  map_add':=by
   intro x y
   ext<;>simp[sec]<;>ring
  map_smul':=by
   intro r x
   ext<;>simp[sec]<;>ring}
lemma family {b:ℝ}(hb:0<b) (hb':b<1):
  Secant.Fam (F b) (L b) (φ b) (domain b):=by
 refine⟨?_,?_,?_,domain_open b,?_,?_⟩
 ·unfold F field
  fun_prop
 ·apply contDiff_clm_apply_iff.mpr
  intro u
  change ContDiff ℝ 1 (λ q↦sec b q u)
  unfold sec
  fun_prop
 ·intro x y
  change F b x-F b y=sec b (x,y) (x-y)
  ext<;>simp[F,field,sec]<;>ring
 ·intro q hq t ht
  exact(dConst t q.1).prodMk ((flowEx hq.1 hb hb' hq.2).1 t ht)
 ·intro q hq
  exact Prod.ext rfl (flowEx hq.1 hb hb' hq.2).2
def D (b:ℝ) (q:Input) (T:ℝ):Input×ℝ→L[ℝ] St:=
 ContinuousLinearMap.snd ℝ ℝ St∘L Secant.derivative (F b) (L b) (φ b) q T
lemma strict {m b T:ℝ}{p:St}(hm:1<m) (hb:0<b) (hb':b<1)
  (hp:PosS m b p) (ht:0<T):
  HSFD (endSt b) (D b (m,p) T) ((m,p),T):=
 ((family hb hb').strict (p:=(m,p)) ⟨hm,hp⟩ ht).snd
lemma solves {m b:ℝ}{c:Cy m b}(hm:1<m) (hb:0<b) (hb':b<1):
  ∀ᶠ q in 𝓝 (m,c.state 0),
   Fwd q.1 b (λ t↦endSt b (q,t))∧endSt b (q,0)=q.2:=by
 filter_upwards[(domain_open b).mem_nhds (inside hm hb c)] with q hq
 exact flowEx hq.1 hb hb' hq.2
lemma joint {m b T:ℝ}{c:Cy m b}(hm:1<m) (hb:0<b) (hb':b<1)
  (ht:0<T):
  ∃(ψ:(ℝ×St)×ℝ→St) (d:((ℝ×St)×ℝ)→L[ℝ] St),
   (∀ᶠ q in 𝓝 (m,c.state 0),Fwd q.1 b (λ t↦ψ (q,t))∧ψ (q,0)=q.2)∧
   HSFD ψ d ((m,c.state 0),T):=
 ⟨_,_,solves hm hb hb',strict hm hb hb' (inside hm hb c).2 ht⟩
lemma value {m b:ℝ}(hm:1<m) (hb:0<b) (hb':b<1) (c:Cy m b)
  (t:ℝ) (ht:0≤t):φ b (m,c.state 0) t=(m,c.state t):=by
 obtain⟨hf,hi⟩:=flowEx hm hb hb' (inside hm hb c).2
 exact Prod.ext rfl (hf.eq_on (g:=c.state) (λ t _↦c.deriv t) hi t ht)
lemma column {m b T:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:Cy m b) (ht:0<T) (p:Input):
  let q:Input:=(m,c.state 0)
  let a:ℝ→Input:=λ t↦(m,c.state t)
  ∃f:ℝ→Input,f 0=p∧(∀t,HD f (L b (a t,a t) (f t)) t)∧
   f T=Secant.K (L b) (φ b) (q,q) T p:=by
 intro q a
 let A:=λ t↦L b (a t,a t)
 have ca:Cts a:=
  cConst.prodMk (contIff.mpr λ t↦(c.deriv t).continuousAt)
 have h:=family hb hb'
 have hc:Cts A:=h.diff.continuous.comp (ca.prodMk ca)
 obtain⟨f,df,i⟩:=LinT.solve hc p
 refine⟨f,i,df,?_⟩
 have hq:q∈domain b:=inside hm hb c
 let g:=λ t↦Secant.K (L b) (φ b) (q,q) t p
 have dg (t:ℝ) (hs:0≤t):HD g (A t (g t)) t:=by
  have d:=h.applied hq hq p t hs
  rw[show φ b q t=a t from value hm hb hb' c t hs] at d
  exact d
 have e:f 0=g 0:=by unfold g; rw[i,(h.eqn hq hq).1]; rfl
 obtain⟨K,hK⟩:=LinT.bound hc 0 T
 exact odeUnique (v:=λ t↦A t) (s:=λ _↦univ)
  (K:=K) (λ t hs↦(hK t (coInCc hs)).lipschitzOnWith)
  (λ t _↦(df t).continuousAt.continuousWithinAt)
  (λ t _↦(df t).hasDerivWithinAt) (λ _ _↦trivial)
  (λ t hs↦(dg t hs.1).continuousAt.continuousWithinAt)
  (λ t hs↦(dg t hs.1).hasDerivWithinAt) (λ _ _↦trivial)
  e (show T∈Icc 0 T from⟨ht.le,leR⟩)
lemma differential {m b T:ℝ}{c:Cy m b}
  (hm:1<m) (hb:0<b) (hb':b<1) (hT:Sh.fund c T)
  (d:ℝ) (p:St):
  ∃y:ℝ→St,y 0=p∧
   (∀t,HD y (c.v t*(y t).1+c.x t*(y t).2.1,
    (y t).2.2,b*(1-b)*(d-(y t).2.1-(y t).1)-(y t).2.2) t)∧
   ∀s:ℝ,fderiv ℝ (endSt b) ((m,c.state 0),T) ((d,p),s)=
    y T+s•field m b (c.state 0):=by
 obtain⟨f,fi,df,ft⟩:=column hm hb hb' c hT.1 (d,p)
 have cf (t:ℝ):HD (λ t↦(f t).1) 0 t:=by
  apply(df t).hasFDerivAt.fst.hasDerivAt.congr_deriv
  simp only[ContinuousLinearMap.comp_apply,
   ContinuousLinearMap.toSpanSingleton_apply,one_smul]
  rfl
 have hf (t:ℝ):(f t).1=d:=
  (is_const_of_deriv_eq_zero (λ t↦(cf t).differentiableAt)
   (λ t↦(cf t).deriv) t 0).trans (argEq Prod.fst fi)
 refine⟨λ t↦(f t).2,argEq Prod.snd fi,?_,?_⟩
 ·intro t
  apply(df t).hasFDerivAt.snd.hasDerivAt.congr_deriv
  simp only[ContinuousLinearMap.comp_apply,
   ContinuousLinearMap.toSpanSingleton_apply,one_smul]
  rw[←hf t]
  rfl
 ·intro s
  have e:c.state T=c.state 0:=by
   simpa only[Cy.state,Prod.mk.injEq,zeroAdd] using hT.2.1 0
  dsimp only
  rw[(strict hm hb hb' (inside hm hb c).2 hT.1).hasFDerivAt.fderiv,ft]
  let q:Input:=(m,c.state 0)
  change(Secant.K (L b) (φ b) (q,q) T (d,p)+s•F b (φ b q T)).2=_
  rw[show φ b q T=(m,c.state T) from value hm hb hb' c T hT.1.le,e]
  rfl
lemma logVar {m b T:ℝ}{c:Cy m b}(hm:1<m) (hb:0<b)
  (hb':b<1) (hT:Sh.fund c T) (p:St):
  ∃u:ℝ→St,ExtS.VarT b T c.x u∧u 0=p∧
   fderiv ℝ (endSt b) ((m,c.state 0),T) ((0,ExtS.lift (c.x 0) p),0)=
    ExtS.lift (c.x 0) (u T):=by
 obtain⟨y,yi,dy,yt⟩:=differential hm hb hb' hT 0 (ExtS.lift (c.x 0) p)
 let u:=λ t↦((y t).1/c.x t,(y t).2.1,(y t).2.2)
 refine⟨u,?_,?_,?_⟩
 ·intro t _
  have dx:=(c.eqs.2.1 t).1
  have hy:=(dy t).hasFDerivAt
  have hx:=(c.eqs.1 t).1.ne'
  refine⟨?_,?_,?_⟩
  ·apply(hy.fst.hasDerivAt.div dx hx).congr_deriv
   simp[u]
   field_simp
   ring
  ·apply hy.snd.fst.hasDerivAt.congr_deriv
   simp[u]
  ·apply hy.snd.snd.hasDerivAt.congr_deriv
   simp[u,mulDiv _ hx]
   ring
 ·simp[u,yi,ExtS.lift,mulDivL _ (c.eqs.1 0).1.ne']
 ·have ex:=(hT.2.1 0).1
  rw[zeroAdd] at ex
  rw[yt]
  simp[u,ExtS.lift,ex,mulDiv _ (c.eqs.1 0).1.ne']
def slice (m:ℝ) (p:St×ℝ):Input×ℝ:=((m,p.1),p.2)
def insert:St×ℝ→L[ℝ] Input×ℝ:=
 ((0:St×ℝ→L[ℝ] ℝ).prod (.fst ℝ St ℝ)).prod (.snd ℝ St ℝ)
lemma jet {m b T:ℝ}{c:Cy m b}(hm:1<m) (hb:0<b)
  (hb':b<1) (hT:Sh.fund c T):Nonempty (ExtS.Jet c T):=by
 let f:=endSt b∘slice m
 let d:=fderiv ℝ (endSt b) ((m,c.state 0),T)∘L insert
 have h:HSFD (slice m) insert (c.state 0,T):=
  ((hasStrictFDerivAt_const m (c.state 0,T)).prodMk hasStrictFDerivAt_fst).prodMk hasStrictFDerivAt_snd
 have df:HSFD f d (c.state 0,T):=by
  have he:=strict hm hb hb' (inside hm hb c).2 hT.1
  unfold d
  rw[he.hasFDerivAt.fderiv]
  exact he.comp (f:=slice m) (c.state 0,T) h
 obtain⟨u,hu,iu,tu⟩:=logVar hm hb hb' hT (1,0,0)
 obtain⟨v,hv,iv,tv⟩:=logVar hm hb hb' hT (0,0,1)
 refine⟨⟨f,?_,d,df,u,v,hu,hv,iu,iv,?_,?_⟩⟩
 ·have hc:CtAt (λ p:St↦(m,p)) (c.state 0):=
   cAtC.prodMk cAtId
  exact hc.eventually (solves hm hb hb')
 ·rw[show ExtS.lift (c.x 0) (1,0,0)=(c.x 0,0,0) by simp[ExtS.lift]] at tu
  exact tu
 ·rw[show ExtS.lift (c.x 0) (0,0,1)=(0,0,1) by simp[ExtS.lift]] at tv
  exact tv
end Bsn.PhFlow
end
section
namespace Bsn.Neutral
open Set Filter Function Topology Orient
private def lin (b X v:ℝ):St→L[ℝ] St:=
 LinearMap.toContinuousLinearMap {
  toFun:=λ y↦(v*y.1+X*y.2.1,y.2.2,b*(1-b)*(0-y.2.1-y.1)-y.2.2)
  map_add':=by intro x y; ext<;>simp<;>ring
  map_smul':=by intro r x; ext<;>simp<;>ring}
def Var {m b:ℝ}(c:Cy m b) (d:ℝ) (y:ℝ→St):Prop:=
 ∀t,HD y (c.v t*(y t).1+c.x t*(y t).2.1,
  (y t).2.2,b*(1-b)*(d-(y t).2.1-(y t).1)-(y t).2.2) t
private lemma tanV {m b:ℝ}(c:Cy m b):
  Var c 0 (λ t↦field m b (c.state t)):=by
 intro t
 obtain⟨dx,dv,da⟩:=c.eqs.2.1 t
 apply((dv.mul dx).prodMk (da.prodMk ((((dv.const_sub m).sub dx).const_mul
  (b*(1-b))).sub da))).congr_deriv
 ext<;>simp[field,Cy.state]<;>ring
lemma jump {m b T d s:ℝ}{c:Cy m b}
  (hT:Sh.fund c T) {y:ℝ→St}(dy:Var c d y)
  (endpt:y T+s•field m b (c.state 0)=y 0) (t:ℝ):
  y (t+T)=y t+(-s)•field m b (c.state t):=by
 let A:=λ u↦lin b (c.x u) (c.v u)
 have hc:Cts A:=by
  have hx:Cts c.x:=
   contIff.mpr λ u↦(c.eqs.2.1 u).1.continuousAt
  have hv:Cts c.v:=
   contIff.mpr λ u↦(c.eqs.2.1 u).2.1.continuousAt
  apply continuous_clm_apply.mpr
  intro w
  change Cts (λ u↦(c.v u*w.1+c.x u*w.2.1,w.2.2,
   b*(1-b)*(0-w.2.1-w.1)-w.2.2))
  exact((hv.mul cConst).add (hx.mul cConst)).prodMk cConst
 let f:=λ u↦y (u+T)-y u
 let g:=λ u↦(-s)•field m b (c.state u)
 have df (u:ℝ):HD f (A u (f u)) u:=by
  apply(((dy (u+T)).comp_add_const u T).sub (dy u)).congr_deriv
  change _=(c.v u*(f u).1+c.x u*(f u).2.1,(f u).2.2,
   b*(1-b)*(0-(f u).2.1-(f u).1)-(f u).2.2)
  rw[(hT.2.1 u).1,(hT.2.1 u).2.1]
  ext<;>simp[f]<;>ring
 have dg (u:ℝ):HD g (A u (g u)) u:=by
  apply((tanV c u).const_smul (-s)).congr_deriv
  exact(mapSm (A u) (-s) (field m b (c.state u))).symm
 have init:f 0=g 0:=by
  simp only[f,g,zeroAdd,neg_smul]
  rw[←endpt]
  abel
 have h:=congrFun (LinT.unique hc df dg init) t
 exact sub_eq_iff_eq_add'.mp h
lemma kernel {m b T d s:ℝ}{c:Cy m b}
  (hm:1<m) (hb:0<b) (hb':b≤1/2) (hT:Sh.fund c T)
  (v0:c.v 0=0) (a0:0<c.a 0) (w:HG.Minors b T 1 c.x)
  {y:ℝ→St}(dy:Var c d y) (u:(y 0).1=0) (v:(y 0).2.1=0)
  (endpt:y T+s•field m b (c.state 0)=y 0):
  (y 0).2.2=0∧s=0∧d=0:=by
 have hx:=λ t↦(c.eqs.1 t).1
 have hc:Cts c.x:=
  contIff.mpr λ t↦(c.eqs.2.1 t).1.continuousAt
 obtain⟨A,B,G,pos,per,adj⟩:=AdjFlow.single hb hb' hx hc hT.1
  (λ t↦(hT.2.1 t).1) w
 let q:Smpl:=⟨T,-s,λ t↦b*(1-b)*c.x t,c.v,c.a,A,B,G,
  λ t↦(y t).1/c.x t,λ t↦(y t).2.1,λ t↦(y t).2.2⟩
 have eq:q.Eqs m b 1 d:=by
  refine⟨hb,hb',hm,one_pos,hT.1,v0,a0,
   λ t↦mulP (mulP hb (by linarith only[hb'])) (hx t),
   λ t↦(pos t).1,λ t↦(pos t).2.1,λ t↦(pos t).2.2,?_,
   λ t↦(hT.2.1 t).2.1,λ t↦(hT.2.1 t).2.2,
   λ t↦(per t).1,λ t↦(per t).2.1,λ t↦(per t).2.2,?_,?_,?_,?_,
   λ t↦(c.eqs.2.1 t).2.1,?_,λ t↦(adj t).1,
   λ t↦(adj t).2.1,λ t↦(adj t).2.2,?_,?_,?_⟩
  ·intro t
   exact argEq (λ x↦b*(1-b)*x) (hT.2.1 t).1
  ·intro t
   simp only[q,jump hT dy endpt t,(hT.2.1 t).1,Prod.fst_add,Prod.smul_fst,
    smEq,field,Cy.state]
   field_simp[(hx t).ne']
  ·intro t
   simp[q,jump hT dy endpt t,field,Cy.state]
  ·intro t
   simp only[q,jump hT dy endpt t,field,Cy.state,Smpl.g,Smpl.p,
    Prod.snd_add,Prod.smul_snd,smEq]
   ring
  ·intro t
   apply((c.eqs.2.1 t).1.const_mul (b*(1-b))).congr_deriv
   simp only[q]
   ring
  ·intro t
   apply(c.eqs.2.1 t).2.2.congr_deriv
   simp only[q,Smpl.g,Smpl.p]
   ring
  ·intro t
   apply((dy t).hasFDerivAt.fst.hasDerivAt.div (c.eqs.2.1 t).1 (hx t).ne').congr_deriv
   simp[q]
   field_simp[(hx t).ne']
   ring
  ·intro t
   apply(dy t).hasFDerivAt.snd.fst.hasDerivAt.congr_deriv
   simp[q]
  ·intro t
   apply(dy t).hasFDerivAt.snd.snd.hasDerivAt.congr_deriv
   simp[q,Smpl.p]
   field_simp[(hx t).ne']
   ring
 obtain⟨h₁,h₂,h₃⟩:=eq.injective rfl (by simp[q,u]) v
 exact⟨h₁,neg_eq_zero.mp h₂,h₃⟩
end Bsn.Neutral
end
section
namespace Bsn.Neutral
open Set Filter Function Topology PhFlow
open scoped ContDiff
abbrev Coord:=ℝ×St
def start:Coord→L[ℝ] St:=
 LinearMap.toContinuousLinearMap {
  toFun:=λ z↦(-z.1,0,z.2.1)
  map_add':=by intro x y; ext<;>simp; ring
  map_smul':=by intro r x; ext<;>simp}
def args:Coord→L[ℝ] Input×ℝ:=
 LinearMap.toContinuousLinearMap {
  toFun:=λ z↦((z.2.2.2,start z),z.2.2.1)
  map_add':=by intro x y; simp
  map_smul':=by intro r x; simp}
def center {m b:ℝ}(c:Cy m b) (T:ℝ):Coord:=
 (-c.x 0,c.a 0,T,m)
def shot (b:ℝ) (z:Coord):Coord:=(z.1,endSt b (args z)-start z)
lemma initial {m b:ℝ}(c:Cy m b) (T:ℝ) (hv:c.v 0=0):
  start (center c T)=c.state 0:=by
 change(-(-c.x 0),(0:ℝ),c.a 0)=(c.x 0,c.v 0,c.a 0)
 rw[neg_neg,hv]
lemma input {m b:ℝ}(c:Cy m b) (T:ℝ) (hv:c.v 0=0):
  args (center c T)=((m,c.state 0),T):=by
 change((m,start (center c T)),T)=_
 rw[initial c T hv]
lemma fixed {m b T:ℝ}{c:Cy m b}(hm:1<m) (hb:0<b) (hb':b<1)
  (hT:Sh.fund c T) (hv:c.v 0=0):
  shot b (center c T)=((center c T).1,0):=by
 have he:c.state T=c.state 0:=by
  simpa only[Cy.state,Prod.mk.injEq,zeroAdd] using hT.2.1 0
 rw[shot,input c T hv,initial c T hv]
 change(_,flow b m (c.state 0) T-c.state 0)=_
 rw[c.flow_eq hm hb hb' hT.1.le,he,sub_self]
lemma rank {m b T:ℝ}{c:Cy m b}
  (hm:1<m) (hb:0<b) (hb':b≤1/2) (hT:Sh.fund c T)
  (v0:c.v 0=0) (a0:0<c.a 0) (w:HG.Minors b T 1 c.x):
  Injective (fderiv ℝ (shot b) (center c T)):=by
 have hb₁:b<1:=by linarith only[hb']
 let q:=center c T
 let E:=fderiv ℝ (endSt b) ((m,c.state 0),T)
 have h:HFD (endSt b) E (args q):=by
  rw[input c T v0]
  exact(strict hm hb hb₁ (c.positive hb 0) hT.1).hasFDerivAt.differentiableAt.hasFDerivAt
 have ds:=(hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=St) (p:=q)).prodMk
  ((h.comp q args.hasFDerivAt).sub start.hasFDerivAt)
 change HFD (shot b) _ q at ds
 apply(injective_iff_map_eq_zero _).mpr
 intro x e
 rw[ds.fderiv] at e
 change(x.1,E ((x.2.2.2,start x),x.2.2.1)-start x)=((0:ℝ),(0:St)) at e
 obtain⟨e₁,e₂⟩:=Prod.mk.inj e
 obtain⟨y,hy,dy,dT⟩:=differential hm hb hb₁ hT x.2.2.2 (start x)
 have hf:y T+x.2.2.1•field m b (c.state 0)=y 0:=
  (dT _).symm.trans ((subEq.mp e₂).trans hy.symm)
 have hu:(y 0).1=0:=by rw[hy]; change-x.1=0; rw[e₁,neg_zero]
 have hi:(y 0).2.1=0:=by rw[hy]; rfl
 obtain⟨ha,ht,hg⟩:=kernel hm hb hb' hT v0 a0 w dy hu hi hf
 rw[hy] at ha
 exact Prod.ext e₁ (Prod.ext ha (Prod.ext ht hg))
lemma branch {m b T:ℝ}{c:Cy m b}
  (hm:1<m) (hb:0<b) (hb':b≤1/2) (hT:Sh.fund c T)
  (v0:c.v 0=0) (a0:0<c.a 0) (w:HG.Minors b T 1 c.x):
  ∃(M X a L:Fn),M 0=m∧X 0=c.x 0∧a 0=c.a 0∧L 0=T∧
   CDAt ℝ ∞ M 0∧CDAt ℝ ∞ X 0∧CDAt ℝ ∞ a 0∧
   CDAt ℝ ∞ L 0∧HD X (-1) 0∧
   ∀ᶠ s in 𝓝 (0:ℝ),1<M s∧0<L s∧PosS (M s) b (X s,0,a s)∧
    flow b (M s) (X s,0,a s) (L s)=(X s,0,a s):=by
 have hb₁:b<1:=by linarith only[hb']
 let q:=center c T
 let f:=shot b
 have fix:f q=(q.1,0):=fixed hm hb hb₁ hT v0
 let i:=λ z:Coord↦(z.2.2.2,start z,z.2.2.1)
 have ci:CDAt ℝ ∞ i q:=by unfold i; fun_prop
 have ie:i q=(m,c.state 0,T):=by
  change(m,start (center c T),T)=_
  rw[initial c T v0]
 have cf:CDAt ℝ ∞ f q:=by
  have e:CDAt ℝ ∞ (λ z:ℝ×St×ℝ↦flow b z.1 z.2.1 z.2.2) (i q):=by
   rw[ie]
   exact smooth_flow hm hb hb₁ (c.positive hb 0) hT.1
  exact contDiffAt_fst.prodMk ((e.comp q ci).sub start.contDiff.contDiffAt)
 let D:=fderiv ℝ f q
 have inj:Injective D:=rank hm hb hb' hT v0 a0 w
 have sur:Surjective D:=(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp inj
 let e:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
 have df:HFD f (e:Coord→L[ℝ] Coord) q:=
  (cf.differentiableAt (by simp)).hasFDerivAt
 let z:=λ s:ℝ↦(q.1+s,(0:St))
 have cz:CDAt ℝ ∞ z 0:=
  (contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_const
 have z0:z 0=f q:=by simp only[z,addZ,fix]
 let γ:=cf.localInverse df (by simp)∘z
 have g0:γ 0=q:=by
  unfold γ
  rw[comp_apply,z0]
  exact cf.localInverse_apply_image df (by simp)
 have cg:CDAt ℝ ∞ γ 0:=by
  exact ContDiffAt.comp 0 (by rw[z0]; exact cf.to_localInverse df (by simp)) cz
 have sol:∀ᶠ s in 𝓝 (0:ℝ),f (γ s)=z s:=by
  have hz:Tendsto z (𝓝 0) (𝓝 (f q)):=z0▸cz.continuousAt.tendsto
  exact hz.eventually (Continuation.contDiffAt_eventually_right_inv cf df).1
 let X:=λ t↦-(γ t).1
 have dx:HD X (-1) 0:=by
  apply((dId (0:ℝ)).const_add q.1).neg.congr_of_eventuallyEq
  exact sol.mono λ s hs↦argEq (λ p↦-p.1) hs
 refine⟨λ s↦(γ s).2.2.2,X,λ s↦(γ s).2.1,λ s↦(γ s).2.2.1,?_,?_,?_,?_,
  cg.snd.snd.snd,cg.fst.neg,cg.snd.fst,cg.snd.snd.fst,dx,?_⟩
 ·simp only[g0,q,center]
 ·simp only[X,g0,q,center,neg_neg]
 ·simp only[g0,q,center]
 ·simp only[g0,q,center]
 have adm:i q∈Coupled.admissible b:=by rw[ie]; exact⟨hm,c.positive hb 0,hT.1⟩
 have near:∀ᶠ t in 𝓝 (0:ℝ),i (γ t)∈Coupled.admissible b:=by
  have hg:Tendsto γ (𝓝 0) (𝓝 q):=g0▸cg.continuousAt.tendsto
  exact(ci.continuousAt.tendsto.comp hg).eventually ((Coupled.admOpen b).eventually_mem adm)
 filter_upwards[sol,near] with s hs hp
 exact⟨hp.1,hp.2.2,hp.2.1,subEq.mp (argEq Prod.snd hs)⟩
end Bsn.Neutral
end
section
namespace Bsn
open Set Filter Function Topology
namespace Persistence
lemma lower {f d:ℝ→ℝ}{L:ℝ}(df:∀t:ℝ,0≤t→HD f (d t) t)
  (init:L≤f 0) (rise:∀t:ℝ,0≤t→f t<L→0<d t):
  ∀t:ℝ,0≤t→L≤f t:=by
 intro t ht
 by_contra! bad
 have cf:CtOn f (Icc 0 t):=
  λ u hu↦(df u hu.1).continuousAt.continuousWithinAt
 obtain⟨s,hs,hmin⟩:=ccIcc.exists_isMinOn (nonempty_Icc.mpr ht) cf
 have hs':=(minIff.mp hmin t ⟨ht,leR⟩).trans_lt bad
 have pos:=rise s hs.1 hs'
 have hs0:0<s:=hs.1.lt_of_ne λ e↦hs'.not_ge (e▸init)
 apply pos.not_ge
 apply le_of_tendsto (df s hs.1).tendsto_slope_zero_left
 filter_upwards[selfNhd,subNhd
  (ltNhd (subN.mpr hs0))] with r hr hl
 change r<0 at hr
 change 0-s< r at hl
 have cmp:=minIff.mp hmin (s+r)
  ⟨by linarith only[hl],by linarith only[hr,hs.2]⟩
 simp only[smEq]
 exact mulNP (inv_nonpos.mpr hr.le) (subNN.mpr cmp)
lemma upper {f d:ℝ→ℝ}{M:ℝ}(df:∀t:ℝ,0≤t→HD f (d t) t)
  (init:f 0≤M) (fall:∀t:ℝ,0≤t→M<f t→d t<0):
  ∀t:ℝ,0≤t→f t≤M:=by
 intro t ht
 apply neg_le_neg_iff.mp
 exact lower (f:=λ u↦-f u) (d:=λ u↦-d u) (λ u hu↦(df u hu).neg)
  (neg_le_neg init) (λ u hu h↦neg_pos.mpr (fall u hu (neg_lt_neg_iff.mp h))) t ht
lemma fraction {m c a:ℝ}{x f g d:ℝ→ℝ}(hm:0<m) (hc:0<c) (ha:0<a)
  (hx:∀t:ℝ,0≤t→0<x t) (hf:0<f 0)
  (dx:∀t:ℝ,0≤t→HD x (d t) t)
  (growth:∀t:ℝ,0≤t→d t≤m*x t)
  (df:∀t:ℝ,0≤t→HD f (c*(g t-f t)) t)
  (input:∀t:ℝ,0≤t→a*x t≤g t):
  ∃k:ℝ,0<k∧∀t:ℝ,0≤t→k*x t≤f t:=by
 let k:=min (f 0/x 0) (c*a/(m+c))
 have hk:0<k:=lt_min (divP hf (hx 0 leR)) (by positivity)
 have hk₀:k*x 0≤f 0:=(leDiv (hx 0 leR)).mp (min_le_left _ _)
 have hk₁:k*(m+c)≤c*a:=
  (leDiv (add_pos hm hc)).mp (minLeR _ _)
 have cmp:∀t:ℝ,0≤t→0≤f t-k*x t:=by
  refine lower (f:=λ t↦f t-k*x t) (d:=λ t↦c*(g t-f t)-k*d t)
   (λ t ht↦(df t ht).sub ((dx t ht).const_mul k)) (subNN.mpr hk₀) ?_
  intro t ht h
  linarith only[mulLeR hk₁ (hx t ht).le,
   mulLeL (growth t ht) hk.le,
   mulLeL (input t ht) hc.le,mulPN hc h]
 exact⟨k,hk,λ t ht↦subNN.mp (cmp t ht)⟩
lemma bounds {m b:ℝ}{w:ℝ→St}(h:Fwd m b w)
  (hm:1<m) (hb:0<b) (hb':b<1) (hp:PosS m b (w 0)):
  ∃L M:ℝ,0<L∧∀t:ℝ,0≤t→
   (w t).1∈Icc L M∧m-(w t).2.1∈Icc L M∧m-(w t).2.1-(w t).2.2/b∈Icc L M:=by
 let x:=λ u↦(w u).1
 let y:=λ u↦m-(w u).2.1
 let z:=λ u↦m-(w u).2.1-(w u).2.2/b
 have d (t:ℝ) (ht:0≤t):=physical_deriv hb (h t ht)
 have pos:=h.positive hb hb' hp
 have px (t:ℝ) (ht:0≤t):0<x t:=(pos t ht).1
 have py (t:ℝ) (ht:0≤t):0<y t:=(pos t ht).2.1
 have pz (t:ℝ) (ht:0≤t):0<z t:=(pos t ht).2.2
 have dx (t:ℝ) (ht:0≤t):HD x ((m-y t)*x t) t:=(d t ht).1
 have dy (t:ℝ) (ht:0≤t):HD y (b*(z t-y t)) t:=(d t ht).2.1
 have dz (t:ℝ) (ht:0≤t):HD z ((1-b)*(x t-z t)) t:=(d t ht).2.2
 have gr (t:ℝ) (ht:0≤t):(m-y t)*x t≤m*x t:=
  mulLeR (subLe _ (py t ht).le) (px t ht).le
 have hm₀:0<m:=zeroLt.trans hm
 have hc:=subP.mpr hb'
 obtain⟨a,ha,za⟩:=fraction hm₀ hc zeroLt px (pz 0 leR) dx gr dz
  (λ _ _↦(oneM _).le)
 obtain⟨k,hk,yk⟩:=fraction hm₀ hb ha px (py 0 leR) dx gr dy za
 let M:=max (max (x 0) (y 0)) (max (z 0) (m/k))
 have cap:m/k≤M:=(leMaxR _ _).trans (leMaxR _ _)
 have ux:∀t:ℝ,0≤t→x t≤M:=by
  refine upper dx ((leMaxL _ _).trans (leMaxL _ _)) ?_
  intro t ht big
  have hh:=(divLt hk).mp (cap.trans_lt big)
  rw[mulC] at hh
  exact mul_neg_of_neg_of_pos (subN.mpr (hh.trans_le (yk t ht))) (px t ht)
 have uz:∀t:ℝ,0≤t→z t≤M:=
  upper dz ((leMaxL _ _).trans (leMaxR _ _)) λ t ht big↦
   mulPN hc (subN.mpr ((ux t ht).trans_lt big))
 have uy:∀t:ℝ,0≤t→y t≤M:=
  upper dy ((leMaxR _ _).trans (leMaxL _ _)) λ t ht big↦
   mulPN hb (subN.mpr ((uz t ht).trans_lt big))
 let G:=λ t↦Real.log (x t)-y t/b-z t/(1-b)
 let B:=min (G 0) (Real.log m-M/b-M/(1-b))
 have dG (t:ℝ) (ht:0≤t):HD G (m-x t) t:=by
  have ht':=px t ht
  apply((((dx t ht).log ht'.ne').sub ((dy t ht).div_const b)).sub
   ((dz t ht).div_const (1-b))).congr_deriv
  field_simp
  ring
 have gl:∀t:ℝ,0≤t→B≤G t:=by
  refine lower dG (min_le_left _ _) ?_
  intro t ht small
  have cap':G t<Real.log m-M/b-M/(1-b):=small.trans_le (minLeR _ _)
  apply subP.mpr
  apply(Real.log_lt_log_iff (px t ht) hm₀).mp
  unfold G at cap'
  linarith only[cap',divLeR (uy t ht) hb.le,
   divLeR (uz t ht) hc.le]
 have lx (t:ℝ) (ht:0≤t):Real.exp B≤x t:=by
  rw[←Real.le_log_iff_exp_le (px t ht)]
  apply(gl t ht).trans
  exact(subLe _ (divP (pz t ht) hc).le).trans
   (subLe _ (divP (py t ht) hb).le)
 let L:=min (Real.exp B) (min (k*Real.exp B) (a*Real.exp B))
 refine⟨L,M,lt_min (expP _) (lt_min (by positivity) (by positivity)),?_⟩
 intro t ht
 refine⟨⟨(min_le_left _ _).trans (lx t ht),ux t ht⟩,⟨?_,uy t ht⟩,⟨?_,uz t ht⟩⟩
 ·exact((minLeR _ _).trans (min_le_left _ _)).trans
   ((mulLeL (lx t ht) hk.le).trans (yk t ht))
 ·exact((minLeR _ _).trans (minLeR _ _)).trans
   ((mulLeL (lx t ht) ha.le).trans (za t ht))
end Persistence
lemma Fwd.persistF {m b:ℝ}{w:ℝ→St}(h:Fwd m b w)
  (hm:1<m) (hb:0<b) (hb':b<1) (hp:PosS m b (w 0)):
  ∃K:Set St,Cpct K∧(∀p∈K,PosS m b p)∧
   ∀t:ℝ,0≤t→w t∈K:=by
 obtain⟨L,M,hL,bounds⟩:=Persistence.bounds h hm hb hb' hp
 let D:Set St:=Icc L M×ˢ Icc L M×ˢ Icc L M
 let F:St→St:=λ p↦(p.1,m-p.2.1,b*(p.2.1-p.2.2))
 have hc:Cts F:=by unfold F; fun_prop
 have compact:Cpct D:=ccIcc.prod (ccIcc.prod ccIcc)
 refine⟨F '' D,compact.image hc,?_,?_⟩
 ·rintro p ⟨q,hq,rfl⟩
  simp only[F,PosS,sub_sub_cancel,mulDivL _ hb.ne']
  exact⟨hL.trans_le hq.1.1,hL.trans_le hq.2.1.1,hL.trans_le hq.2.2.1⟩
 ·intro t ht
  refine⟨((w t).1,m-(w t).2.1,m-(w t).2.1-(w t).2.2/b),bounds t ht,?_⟩
  simp[F,mulDiv _ hb.ne']
end Bsn
end
section
namespace Bsn
open Set Filter Function Topology Metric
lemma Fwd.through_limit {m b:ℝ}{f:ℝ→St}{S:Set St}
  (h:Fwd m b f) (hm:1<m) (hb:0<b) (hb':b<1)
  (hs:Cpct S) (hp:∀p∈S,PosS m b p)
  (hf:∀t,0≤t→f t∈S) {p:St}(cl:MapClusterPt p atTop f):
  ∃g:ℝ→St,g 0=p∧(∀t,MapClusterPt (g t) atTop f)∧
   (∀t,HD g (field m b (g t)) t):=by
 obtain⟨U,hU,lim⟩:=mapClusterPt_iff_ultrafilter.mp cl
 have top (s:ℝ):Tendsto (λ t:ℝ↦t+s) (U:Filter ℝ) atTop:=
  (tendsto_atTop_add_const_right atTop s tendsto_id).mono_left hU
 have compact (s:ℝ):∃q∈S,Tendsto (λ t:ℝ↦f (t+s)) (U:Filter ℝ) (𝓝 q):=by
  have ev:∀ᶠ t in (U:Filter ℝ),f (t+s)∈S:=
   ((top s).eventually (evGE 0)).mono λ t ht↦hf _ ht
  exact hs.ultrafilter_le_nhds (U.map (λ t↦f (t+s))) (le_principal_iff.mpr ev)
 choose g hg conv using compact
 have zero:g 0=p:=
  tendsto_nhds_unique (conv 0) (by simpa only[addZ] using lim)
 have mem (s:ℝ):MapClusterPt (g s) atTop f:=
  MapClusterPt.of_comp (u:=f) (top s) (conv s).mapClusterPt
 refine⟨g,zero,mem,?_⟩
 intro t
 let s:=t-1
 let w:=flow b m (g s)
 obtain⟨dw,iw⟩:=flowEx hm hb hb' (hp (g s) (hg s))
 have cmp (u:ℝ) (hu:s≤u):g u=w (u-s):=by
  apply tendsto_nhds_unique (conv u)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain⟨δ,hd,near⟩:=dw.near (subNN.mpr hu) he
  filter_upwards[Metric.tendsto_nhds.mp (conv s) δ hd,
   (top s).eventually (evGE 0)] with r hr hpos
  have init:dist (f (0+(r+s))) (w 0)<δ:=by
   rw[zeroAdd,show w 0=g s from iw]
   exact hr
  have e:=near _ (h.shift hpos) init
  rw[show u-s+(r+s)=r+u by ring] at e
  exact e
 have lt:s<t:=by unfold s; linarith
 have eq:g=ᶠ[𝓝 t] λ u↦w (u-s):=by
  filter_upwards[ltNhd lt] with u hu using cmp u hu.le
 rw[cmp t lt.le]
 exact((dw (t-s) (subNN.mpr lt.le)).comp_sub_const t s).congr_of_eventuallyEq eq
lemma Fwd.omega {m b:ℝ}{f:ℝ→St}{S:Set St}
  (h:Fwd m b f) (hm:1<m) (hb:0<b) (hb':b<1)
  (hs:Cpct S) (hp:∀p∈S,PosS m b p)
  (hf:∀t,0≤t→f t∈S):
  ∃K:Set St,K⊆S∧Cpct K∧K.Nonempty∧
   (∀p∈K,∀U:Set St,IsOpen U→p∈U→∃t:ℝ,0≤t∧f t∈U)∧
   ∀p∈K,∃g:ℝ→St,g 0=p∧(∀t,g t∈K)∧
    (∀t,HD g (field m b (g t)) t):=by
 let K:Set St:={p | MapClusterPt p atTop f}
 have ev:∀ᶠ t in atTop,f t∈S:=(evGE 0).mono hf
 have sub:K⊆S:=λ _ hp'↦hs.isClosed.mem_of_mapClusterPt hp' ev
 obtain⟨p,_,cl⟩:=hs.exists_mapClusterPt_of_frequently ev.frequently
 refine⟨K,sub,hs.of_isClosed_subset isClosed_setOfPred_clusterPt sub,⟨p,cl⟩,?_,
  λ _ hq↦h.through_limit hm hb hb' hs hp hf hq⟩
 intro q hq U hU hu
 have many:=mapClusterPt_iff_frequently.mp hq U (hU.mem_nhds hu)
 obtain⟨t,ht,ht'⟩:=(many.and_eventually (evGE 0)).exists
 exact⟨t,ht',ht⟩
end Bsn
end
section
namespace Bsn
open Set Filter Function Topology Metric
lemma secPos {m b:ℝ}(hm:1<m) (hb:0<b) {p:ℝ×ℝ}
  (hp:p∈plane m b):PosS m b (start p):=by
 have hx:m<p.1:=hp.1
 have ha:p.2<b*m:=hp.2
 have h0:0<m:=zeroLt.trans hm
 simp only[PosS,start,subZ]
 exact⟨h0.trans hx,h0,subP.mpr ((divLt hb).mpr (by rwa[mulC]))⟩
lemma secLim {m b:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  {p:ℝ×ℝ}(hp:p∈plane m b):
  ∃(w:ℝ→St) (K:Set St),Fwd m b w∧w 0=start p∧Cpct K∧
   (∀q∈K,PosS m b q)∧(m,0,0)∉K∧
   (∀q∈K,∃g:ℝ→St,g 0=q∧(∀t,g t∈K)∧
    (∀t,HD g (field m b (g t)) t))∧
   K.Nonempty∧
   (∀q∈K,∀U:Set St,IsOpen U→q∈U→∃t:ℝ,0≤t∧w t∈U):=by
 let w:=flow b m (start p)
 obtain⟨hw,iw⟩:=flowEx hm hb hb' (secPos hm hb hp)
 have pos:PosS m b (w 0):=by rw[show w 0=start p from iw]; exact secPos hm hb hp
 obtain⟨S,hS,hpS,hwS⟩:=hw.persistF hm hb hb' pos
 obtain⟨δ,hd,sep⟩:=hw.separated hm hb hb' (by rw[iw]; rfl)
  (by rw[iw]; exact hp.1) (λ t ht↦(hw.positive hb hb' pos t ht).1)
 let D:=S ∩ {q:St | δ≤dist q (m,0,0)}
 have hD:Cpct D:=
  hS.inter_right (closedLe cConst (cId.dist cConst))
 obtain⟨K,sub,compact,ne,visit,full⟩:=hw.omega hm hb hb' hD (λ q hq↦hpS q hq.1)
  (λ t ht↦⟨hwS t ht,sep t ht⟩)
 refine⟨w,K,hw,iw,compact,λ q hq↦hpS q (sub hq).1,?_,full,ne,visit⟩
 intro he
 have bad:δ≤dist ((m,0,0):St) (m,0,0):=(sub he).2
 exact hd.not_ge (by simpa only[dist_self] using bad)
lemma smith {m b:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (pb:∀K:Set St,Cpct K→(∀p∈K,PosS m b p)→(m,0,0)∉K→
   (∀p∈K,∃g:ℝ→St,g 0=p∧(∀t,g t∈K)∧
    (∀t,HD g (field m b (g t)) t))→
   K.Nonempty→∃c:Cy m b,∃t,c.state t∈K)
  (attracts:∀c:Cy m b,Attracts c):
  ∀p∈plane m b,∃(w:ℝ→St) (c:Cy m b),
   Fwd m b w∧w 0=start p∧Tends w c:=by
 intro p hp
 obtain⟨w,K,hw,iw,compact,pos,away,full,ne,visit⟩:=secLim hm hb hb' hp
 obtain⟨c,s,hs⟩:=pb K compact pos away full ne
 obtain⟨U,hU,hc,attracted⟩:=attracts c
 obtain⟨T,hT,hTU⟩:=visit (c.state s) hs U hU (hc ⟨s,rfl⟩)
 have tail:=attracted _ (hw.shift hT) (by simpa only[zeroAdd] using hTU)
 refine⟨w,c,hw,iw,?_⟩
 intro V hV hv
 obtain⟨u,hu⟩:=eventually_atTop.mp (tail V hV hv)
 apply eventually_atTop.mpr
 refine⟨u+T,λ t ht↦?_⟩
 simpa only[subAdd] using hu (t-T) (le_sub_iff_add_le.mpr ht)
lemma cycle_of_repeat {m b:ℝ}{K:Set St}(hc:Cpct K)
  (hp:∀p∈K,PosS m b p) (hb:0<b) (g:ℝ→St)
  (hg:∀t,g t∈K) (dg:∀t,HD g (field m b (g t)) t)
  (hn:∃u v,(g u).1≠(g v).1) (rep:∃u v,u<v∧g u=g v):
  ∃c:Cy m b,∃t,c.state t∈K:=by
 obtain⟨s,t,lt,eq⟩:=rep
 obtain⟨_,hL⟩:=LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
  hc (fieldLip m b).locallyLipschitzOn
 have he:g (s+(t-s))=g s:=by rw[add_sub_cancel,eq]
 have pe:=ODE_solution_unique_univ (v:=λ _↦field m b) (s:=λ _↦K)
  (f:=λ u↦g (u+(t-s))) (g:=g) (λ _↦hL)
  (λ u↦⟨(dg _).comp_add_const u (t-s),hg _⟩) (λ u↦⟨dg u,hg u⟩) he
 let x:=λ u↦(g u).1
 let v:=λ u↦(g u).2.1
 let a:=λ u↦(g u).2.2
 have cyc:SC m b b 1 (1-b) x v a:=by
  refine⟨?_,?_,⟨t-s,subP.mpr lt,?_⟩,?_⟩
  ·intro u
   obtain⟨px,py,pz⟩:=hp _ (hg u)
   refine⟨px,subP.mp py,?_⟩
   rw[mulC]
   exact(divLt hb).mp (subP.mp pz)
  ·intro u
   have d:=(dg u).hasFDerivAt
   refine⟨d.fst.hasDerivAt.congr_deriv ?_,d.snd.fst.hasDerivAt.congr_deriv ?_,
    d.snd.snd.hasDerivAt.congr_deriv ?_⟩
   ·simp[field,x,v]
   ·simp[field,a]
   ·simp[field,x,v,a]
    ring
  ·intro u
   have e:g (u+(t-s))=g u:=congrFun pe u
   simp only[x,v,a,e,and_self]
  ·obtain⟨u,w,neq⟩:=hn
   exact⟨u,w,Or.inl neq⟩
 exact⟨⟨x,v,a,cyc⟩,0,hg 0⟩
end Bsn
end
section
namespace Bsn.InvS
open Function Filter Set Topology
private lemma length_bound {m b:ℝ}{K:Set St}(h:InvS m b K)
  (nz:∀p∈K,p.2.1=0→p.2.2≠0)
  (g:ℝ→St) (hg:∀t,g t∈K) (dg:∀t,HD g (field m b (g t)) t)
  (s:ℝ):∃H:ℝ,∀l r:ℝ,l< r→
   (∀t∈Icc l r,s*(g t).2.1=|(g t).2.1|)→ r-l≤H:=by
 let G:=λ p:St↦(field m b p).2.2
 have cG:Cts G:=(fieldLip m b).continuous.snd.snd
 have c:CtOn (λ p:St↦G p/p.1) K:=
  cG.continuousOn.div cFst.continuousOn (λ p hp↦(h.pos p hp).1.ne')
 obtain⟨C,hC⟩:=h.compact.exists_bound_of_continuousOn c
 let e:=λ p:St↦s*(C+1)*p.1+p.2.1*p.2.2
 let d:=λ p:St↦|p.2.1| *p.1+p.2.2^2
 obtain⟨B,hB⟩:=h.compact.exists_bound_of_continuousOn
  (f:=e) (by unfold e; fun_prop)
 obtain⟨p,hp,low⟩:=h.compact.exists_isMinOn ⟨_,hg 0⟩
  (f:=d) (by unfold d; fun_prop)
 have pos:0<d p:=by
  by_cases hv:p.2.1=0
  ·exact add_pos_of_nonneg_of_pos (mulNN (absNN _) (h.pos p hp).1.le)
    (sqPos (nz p hp hv))
  exact addPN (mulP (abs_pos.mpr hv) (h.pos p hp).1) (sqNN _)
 let D:=λ p:St↦s*(C+1)*(p.2.1*p.1)+(p.2.2*p.2.2+p.2.1*G p)
 have de (t:ℝ):HD (e∘g) (D (g t)) t:=by
  have d₁:=(dg t).hasFDerivAt
  apply((d₁.fst.hasDerivAt.const_mul (s*(C+1))).add
   (d₁.snd.fst.hasDerivAt.mul d₁.snd.snd.hasDerivAt)).congr_deriv
  simp[D,G,field]
 refine⟨(B+B)/d p,?_⟩
 intro l r hl hs
 obtain⟨t,ht,dt⟩:=exists_hasDerivAt_eq_slope (e∘g) (D∘g) hl
  (λ u _↦(de u).continuousAt.continuousWithinAt) (λ u _↦de u)
 have bound:|G (g t)|≤C*(g t).1:=by
  have H:=hC _ (hg t)
  rw[Real.norm_eq_abs,abs_div,abs_of_pos (h.pos _ (hg t)).1] at H
  exact(divLe (h.pos _ (hg t)).1).mp H
 have aux:-((g t).2.1*G (g t))≤|(g t).2.1| *(C*(g t).1):=by
  refine(neg_le_abs _).trans ?_
  rw[abs_mul]
  exact mulLeL bound (absNN _)
 have lb:d p≤D (g t):=by
  refine(minIff.mp low _ (hg t)).trans ?_
  unfold d D
  linear_combination aux-(C+1)*(g t).1*(hs t (ooInCc ht))
 change D (g t)=(e (g r)-e (g l))/(r-l) at dt
 have L:=hB _ (hg l)
 have R:=hB _ (hg r)
 rw[Real.norm_eq_abs] at L R
 rw[dt,leDiv (subP.mpr hl)] at lb
 rw[leDiv pos,mulC]
 linarith only[lb,(neg_le_abs _).trans L,(le_abs_self _).trans R]
private lemma hits {m b:ℝ}{K:Set St}(h:InvS m b K)
  (nz:∀p∈K,p.2.1=0→p.2.2≠0)
  (g:ℝ→St) (hg:∀t,g t∈K) (dg:∀t,HD g (field m b (g t)) t):
  ∃H:ℝ,0<H∧∀l r:ℝ,r-l=H→∃u∈Icc l r,(g u).2.1=0:=by
 obtain⟨A,ha⟩:=h.length_bound nz g hg dg 1
 obtain⟨B,hb⟩:=h.length_bound nz g hg dg (-1)
 let H:=max (max A B) 0+1
 have Hpos:0<H:=by unfold H; linarith only[leMaxR (max A B) 0]
 refine⟨H,Hpos,?_⟩
 intro l r he
 have hl:l< r:=subP.mp (by rw[he]; exact Hpos)
 let v:=λ t↦(g t).2.1
 have cv:CtOn v (Icc l r):=
  λ u _↦(dg u).continuousAt.snd.fst.continuousWithinAt
 by_contra miss
 have no:(0:ℝ)∉v '' Icc l r:=miss
 have mem:=leftIcc.mpr hl.le
 rcases le_total 0 (v l) with h₁ | h₁
 ·have top:=ha l r hl (λ t ht↦by
   have ht':0≤v t:=leNot λ hn↦no
    (isPreconnected_Icc.intermediate_value ht mem cv ⟨hn.le,h₁⟩)
   exact(oneM _).trans (abs_of_nonneg ht').symm)
  rw[he] at top
  unfold H at top
  linarith only[top,leMaxL A B,leMaxL (max A B) 0]
 have top:=hb l r hl (λ t ht↦by
  have ht':v t≤0:=leNot λ hn↦no
   (isPreconnected_Icc.intermediate_value mem ht cv ⟨h₁,hn.le⟩)
  exact(neg_one_mul _).trans (abs_of_nonpos ht').symm)
 rw[he] at top
 unfold H at top
 linarith only[top,leMaxR A B,leMaxL (max A B) 0]
lemma turns_of_nonzero {m b:ℝ}{K:Set St}(h:InvS m b K)
  (nz:∀p∈K,p.2.1=0→p.2.2≠0)
  (g:ℝ→St) (hg:∀t,g t∈K) (dg:∀t,HD g (field m b (g t)) t)
  (t:ℝ):∃l r:ℝ,l<t∧t< r∧(g l).2.1=0∧(g r).2.1=0∧
   (∀u∈Ioo l t,(g u).2.1≠0)∧(∀u∈Ioo t r,(g u).2.1≠0):=by
 let v:=λ u↦(g u).2.1
 have cv:Cts v:=
  contIff.mpr λ u↦(dg u).continuousAt.snd.fst
 have Z:IsClosed {u | v u=0}:=isClosed_eq cv cConst
 have isolated:∀ᶠ u in 𝓝[≠] t,v u≠0:=by
  by_cases e:v t=0
  ·have d:HD v (g t).2.2 t:=by
    apply(dg t).hasFDerivAt.snd.fst.hasDerivAt.congr_deriv
    simp[field]
   exact d.eventually_ne (nz _ (hg t) e)
  exact(cv.continuousAt.eventually_ne e).filter_mono nhdsWithin_le_nhds
 obtain⟨a,hat,ha⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp
  (isolated.filter_mono (nhdsLT_le_nhdsNE t))
 obtain⟨b,htb,hb⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp
  (isolated.filter_mono (nhdsGT_le_nhdsNE t))
 change a<t at hat
 change t<b at htb
 obtain⟨H,_,found⟩:=h.hits nz g hg dg
 obtain⟨ll,hll,el⟩:=found (a-H) a (by ring)
 obtain⟨rr,hrr,er⟩:=found b (b+H) (by ring)
 obtain⟨l,⟨hl,ez⟩,ml⟩:=((ccIcc (a:=a-H) (b:=a)).inter_right Z).exists_isMaxOn
  ⟨ll,hll,el⟩ cOnId
 obtain⟨r,⟨hr,ey⟩,mr⟩:=((ccIcc (a:=b) (b:=b+H)).inter_right Z).exists_isMinOn
  ⟨rr,hrr,er⟩ cOnId
 refine⟨l,r,hl.2.trans_lt hat,htb.trans_le hr.1,ez,ey,?_,?_⟩
 ·intro u hu eq
  rcases le_or_gt u a with h|h
  ·exact hu.1.not_ge (maxIff.mp ml u ⟨⟨hl.1.trans hu.1.le,h⟩,eq⟩)
  exact ha ⟨h,hu.2⟩ eq
 intro u hu eq
 rcases lt_or_ge u b with h|h
 ·exact hb ⟨hu.1,h⟩ eq
 exact hu.2.not_ge (minIff.mp mr u ⟨⟨h,hu.2.le.trans hr.2⟩,eq⟩)
lemma turns {m b:ℝ}{K:Set St}(h:InvS m b K)
  (hb:0<b) (hb':b<1)
  (g:ℝ→St) (hg:∀t,g t∈K) (dg:∀t,HD g (field m b (g t)) t)
  (t:ℝ):∃l r:ℝ,l<t∧t< r∧(g l).2.1=0∧(g r).2.1=0∧
   (∀u∈Ioo l t,(g u).2.1≠0)∧(∀u∈Ioo t r,(g u).2.1≠0):=by
 refine h.turns_of_nonzero ?_ g hg dg t
 intro p hp hv
 rcases h.crest hb hb' hp hv with q|q
 ·exact q.2.ne'
 exact q.2.ne
end Bsn.InvS
end
section
namespace Bsn
open Set Filter Function Topology Metric
namespace Crossing
private lemma crossing {X v:Fn}{l h p q:ℝ}
  (cx:Cts X) (cv:Cts v)
  (a:l<h) (d:p<q) (sep:h<p)
  (ax:∀t∈Ioo l h,0<deriv X t)
  (bx:∀t∈Ioo p q,0<deriv X t)
  (vl:v l=0) (vq:v q=0)
  (va:∀t∈Icc l h,0≤v t) (vb:∀t∈Icc p q,0≤v t)
  (lo:X p≤X l) (hi:X q≤X h) (mid:X l≤X q):
  ∃s t:ℝ,s<t∧X s=X t∧v s=v t:=by
 have ia:InjOn X (Icc l h):=
  (strictOnD (cvxIcc _ _) cx.continuousOn
   (by rwa[intIcc])).injOn
 have ib:InjOn X (Icc p q):=
  (strictOnD (cvxIcc _ _) cx.continuousOn
   (by rwa[intIcc])).injOn
 have sa:Icc (X l) (X q)⊆X '' Icc l h:=
  (Icc_subset_Icc leR hi).trans (ivtIcc a.le cx.continuousOn)
 have sb:Icc (X l) (X q)⊆X '' Icc p q:=
  (Icc_subset_Icc lo leR).trans (ivtIcc d.le cx.continuousOn)
 obtain⟨x,ha,hx⟩:=sa (rightIcc.mpr mid)
 obtain⟨y,hb,hy⟩:=sb (leftIcc.mpr mid)
 obtain⟨s,hs,t,ht,eq,ev⟩:=Cone.crossing cx cv ccIcc ccIcc
  ia ib mid sa sb
  ⟨l,leftIcc.mpr a.le,y,hb,rfl,hy,vl.trans_le (vb y hb)⟩
  ⟨q,rightIcc.mpr d.le,x,ha,rfl,hx,vq.trans_le (va x ha)⟩
 exact⟨s,t,hs.2.trans_lt (sep.trans_le ht.1),eq,ev⟩
private lemma sides {v:Fn}{l r a c:ℝ}(lt:l< r)
  (vl:v l=0) (vr:v r=0)
  (dl:HD v a l) (dr:HD v c r)
  (pos:∀t∈Ioo l r,0<v t):
  0≤a∧c≤0∧∀t∈Icc l r,0≤v t:=by
 refine⟨?_,?_,?_⟩
 ·apply ge_of_tendsto dl.tendsto_slope_zero_right
  filter_upwards[selfNhd,subNhd
   (gtNhd (subP.mpr lt))] with x hx hy
  change 0<x at hx
  change x< r-l at hy
  simp only[smEq,vl,subZ]
  exact(mulP (inv_pos.mpr hx) (pos _ ⟨lt_add_of_pos_right l hx,
   by linarith only[hy]⟩)).le
 ·apply le_of_tendsto dr.tendsto_slope_zero_left
  filter_upwards[selfNhd,subNhd
   (ltNhd (subN.mpr lt))] with x hx hy
  change x<0 at hx
  change l-r<x at hy
  simp only[smEq,vr,subZ]
  exact mulNP (inv_nonpos.mpr hx.le)
   (pos _ ⟨by linarith only[hy],by linarith only[hx]⟩).le
 intro t ht
 rcases ht.1.eq_or_lt with e|lt'
 ·rw[←e,vl]
 rcases ht.2.eq_or_lt with e|lt''
 ·rw[e,vr]
 exact(pos t ⟨lt',lt''⟩).le
private lemma classify {X v a:Fn}{m l r:ℝ}
  (dx:∀t,HD X (v t*X t) t) (dv:∀t,HD v (a t) t)
  (px:∀t,0<X t)
  (side:∀t,v t=0→(X t<m∧0<a t)∨(m<X t∧a t<0))
  (lt:l< r) (vl:v l=0) (vr:v r=0) (miss:∀t∈Ioo l r,v t≠0):
  (X l<m∧m<X r∧(∀t∈Ioo l r,0<deriv X t)∧(∀t∈Icc l r,0≤v t))∨
  (m<X l∧X r<m∧(∀t∈Ioo l r,0<deriv (λ u↦-X u) t)∧
   (∀t∈Icc l r,0≤-v t)):=by
 have cv:CtOn v (Ioo l r):=
  λ t _↦(dv t).continuousAt.continuousWithinAt
 have no:(0:ℝ)∉v '' Ioo l r:=by
  rintro⟨t,ht,he⟩
  exact miss t ht he
 obtain⟨y,hy⟩:=nonempty_Ioo.mpr lt
 rcases le_total 0 (v y) with pos|neg
 ·have hv:∀t∈Ioo l r,0<v t:=λ t ht↦lt_of_not_ge λ hn↦no
   (isPreconnected_Ioo.intermediate_value ht hy cv ⟨hn,pos⟩)
  obtain⟨al,ar,nn⟩:=sides lt vl vr (dv l) (dv r) hv
  refine Or.inl ⟨((side l vl).resolve_right λ u↦al.not_gt u.2).1,
   ((side r vr).resolve_left λ u↦ar.not_gt u.2).1,?_,nn⟩
  intro t ht
  rw[(dx t).deriv]
  exact mulP (hv t ht) (px t)
 have hv:∀t∈Ioo l r,0< -v t:=λ t ht↦neg_pos.mpr (lt_of_not_ge λ hn↦no
  (isPreconnected_Ioo.intermediate_value hy ht cv ⟨neg,hn⟩))
 obtain⟨al,ar,nn⟩:=sides (v:=λ t↦-v t) lt (by simp[vl]) (by simp[vr])
  (dv l).neg (dv r).neg hv
 refine Or.inr ⟨((side l vl).resolve_left λ u↦al.not_gt (neg_neg_of_pos u.2)).1,
  ((side r vr).resolve_right λ u↦ar.not_gt (neg_pos.mpr u.2)).1,?_,nn⟩
 intro t ht
 change 0<deriv (-X) t
 rw[(dx t).neg.deriv,←neg_mul]
 exact mulP (hv t ht) (px t)
private lemma repeat_at_max {m b:ℝ}{K:Set St}(h:InvS m b K)
  (hm:0<m) (hb:0<b) (hb':b<1)
  (g:ℝ→St) (hg:∀t,g t∈K) (dg:∀t,HD g (field m b (g t)) t)
  (top:∀t,(g t).1≤(g 0).1):
  (∃u v,(g u).1≠(g v).1)∧(∃u v,u<v∧g u=g v):=by
 let X:=λ t↦(g t).1
 let v:=λ t↦(g t).2.1
 let a:=λ t↦(g t).2.2
 have dx (t:ℝ):HD X (v t*X t) t:=by
  apply(dg t).hasFDerivAt.fst.hasDerivAt.congr_deriv
  simp[field,X,v]
 have dv (t:ℝ):HD v (a t) t:=by
  apply(dg t).hasFDerivAt.snd.fst.hasDerivAt.congr_deriv
  simp[field,a]
 have cx:Cts X:=contIff.mpr λ t↦(dx t).continuousAt
 have cv:Cts v:=contIff.mpr λ t↦(dv t).continuousAt
 have px (t:ℝ):0<X t:=(h.pos _ (hg t)).1
 have side (t:ℝ) (e:v t=0):(X t<m∧0<a t)∨(m<X t∧a t<0):=
  h.crest hb hb' (hg t) e
 have high:LMax X 0:=Eventually.of_forall top
 have v0:v 0=0:=(mulEq.mp (high.hasDerivAt_eq_zero (dx 0))).resolve_right (px 0).ne'
 obtain⟨l,r,hl,hr,vl,vr,nl,nr⟩:=h.turns hb hb' g hg dg 0
 obtain⟨low,hi,da,va⟩:=(classify dx dv px side hl vl v0 nl).resolve_right
  (λ u↦(u.2.1.trans u.1).not_ge (top l))
 obtain⟨_,low',db,vb⟩:=(classify dx dv px side hr v0 vr nr).resolve_left
  (λ u↦u.1.not_ge hi.le)
 refine⟨⟨l,0,(low.trans hi).ne⟩,?_⟩
 rcases le_total (X r) (X l) with cmp|cmp
 ·obtain⟨_,q,_,rq,_,vq,_,nq⟩:=h.turns hb hb' g hg dg r
  obtain⟨_,hi',dc,vc⟩:=(classify dx dv px side rq vr vq nq).resolve_right
   (λ u↦low'.not_ge u.1.le)
  obtain⟨s,t,lt,hx,hv⟩:=crossing cx cv hl rq hr da dc vl vq va vc
   cmp (top q) (low.trans hi').le
  exact⟨s,t,lt,h.projection hm hb hb' (hg s) (hg t) hx hv⟩
 obtain⟨p,_,pl,_,vp,_,np,_⟩:=h.turns hb hb' g hg dg l
 obtain⟨hi',_,dc,vc⟩:=(classify dx dv px side pl vp vl np).resolve_left
  (λ u↦low.not_ge u.2.1.le)
 obtain⟨s,t,lt,hx,hv⟩:=crossing (X:=λ u↦-X u) (v:=λ u↦-v u)
  cx.neg cv.neg pl hr hl dc db (by simp[v,vp]) (by simp[v,vr]) vc vb
  (neg_le_neg (top p)) (neg_le_neg cmp) (neg_le_neg (low'.trans hi').le)
 exact⟨s,t,lt,h.projection hm hb hb' (hg s) (hg t) (neg_inj.mp hx) (neg_inj.mp hv)⟩
end Crossing
lemma poincare {m b:ℝ}(hm:0<m) (hb:0<b) (hb':b<1):
  ∀K:Set St,Cpct K→(∀p∈K,PosS m b p)→(m,0,0)∉K→
   (∀p∈K,∃g:ℝ→St,g 0=p∧(∀t,g t∈K)∧
    (∀t,HD g (field m b (g t)) t))→
   K.Nonempty→∃c:Cy m b,∃t,c.state t∈K:=by
 intro K hc hp ha hf hn
 have h:InvS m b K:=⟨hc,hp,ha,hf⟩
 obtain⟨p,mem,upper⟩:=hc.exists_isMaxOn hn cFst.continuousOn
 obtain⟨g,hg,pg,dg⟩:=hf p mem
 obtain⟨var,rep⟩:=Crossing.repeat_at_max h hm hb hb' g pg dg
  (λ t↦by rw[hg]; exact maxIff.mp upper _ (pg t))
 exact cycle_of_repeat hc hp hb g pg dg var rep
lemma ordered_of_attracts {m b:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (attracts:∀c:Cy m b,Attracts c):Reduced m b:=
 reduced_of_cover hb hb' (smith hm hb hb' (poincare (one_pos.trans hm) hb hb') attracts)
  attracts
end Bsn
end
section
namespace Ascend
open Set Filter Topology Function Bsn RoundNine
structure Germ {m b:ℝ}(c:Cy m b) (T:ℝ) where
 φ:(ℝ×St)×ℝ→St
 D:((ℝ×St)×ℝ)→L[ℝ] St
 solves:∀ᶠ q in 𝓝 (m,c.state 0),
  Fwd q.1 b (λ t↦φ (q,t))∧φ (q,0)=q.2
 deriv:HSFD φ D ((m,c.state 0),T)
namespace Germ
lemma value {m b T:ℝ}{c:Cy m b}(g:Germ c T) (t:ℝ) (ht:0≤t):
  g.φ ((m,c.state 0),t)=c.state t:=
 g.solves.self_of_nhds.1.eq_on (λ s _↦c.deriv s) g.solves.self_of_nhds.2 t ht
lemma fixed {m b r:ℝ}{c:Cy m b}(s:SJet c r) (g:Germ c s.T)
  (v:St) (t:ℝ):g.D ((0,v),t)=s.D (v,t):=by
 let a:=(c.state 0,s.T)
 let i (z:St×ℝ):=((m,z.1),z.2)
 have hi:=((hasFDerivAt_const (𝕜:=ℝ) m a).prodMk
  (hasFDerivAt_fst (p:=a))).prodMk (hasFDerivAt_snd (p:=a))
 have h:=g.deriv.hasFDerivAt.comp (f:=i) a hi
 have eq:s.φ=ᶠ[𝓝 a] g.φ∘i:=by
  have hq:Tendsto (λ z:St×ℝ↦(m,z.1)) (𝓝 a) (𝓝 (m,c.state 0)):=
   (cAtC.prodMk continuousAt_fst).tendsto
  have hp:Tendsto Prod.fst (𝓝 a) (𝓝 (c.state 0)):=continuousAt_fst.tendsto
  have ht:Tendsto Prod.snd (𝓝 a) (𝓝 s.T):=continuousAt_snd.tendsto
  filter_upwards[hq.eventually g.solves,hp.eventually s.solves,
   ht.eventually (ltNhd s.posT)] with z hz hy hpos
  exact hy.1.eq_on hz.1 (hy.2.trans hz.2.symm) z.2 hpos.le
 exact DFunLike.congr_fun ((h.congr_of_eventuallyEq eq).unique s.deriv.hasFDerivAt) (v,t)
lemma time {m b r:ℝ}{c:Cy m b}(s:SJet c r) (g:Germ c s.T)
  (t:ℝ):s.e (s.D (0,t))=(0,t):=by
 have hv:=g.deriv.hasFDerivAt.comp_hasDerivAt_of_eq s.T
  ((dConst s.T (m,c.state 0)).prodMk (dId s.T)) rfl
 have hv':=g.solves.self_of_nhds.1 s.T s.posT.le
 have ht:s.D (0,1)=field m b (c.state 0):=by
  rw[←g.fixed s]
  exact(hv.unique hv').trans (argEq (field m b) ((g.value _ s.posT.le).trans s.period))
 calc
  _=s.e (s.D (t•((0,1):St×ℝ))):=by simp
  _=_:=by rw[mapSm,mapSm,ht,s.tanV]; simp
abbrev Z:=Sec×ℝ
def base {m b r:ℝ}{c:Cy m b}(s:SJet c r) (y:Sec):St:=
 s.e.symm (y,0)+c.state 0
lemma base_zero {m b r:ℝ}{c:Cy m b}(s:SJet c r):
  base s 0=c.state 0:=by
 change s.e.symm 0+c.state 0=_
 rw[map_zero,zeroAdd]
def residual {m b r:ℝ}{c:Cy m b}(s:SJet c r) (g:Germ c s.T)
  (p:ℝ×Z):Z:=
 s.e (g.φ ((p.1,base s p.2.1),p.2.2)-base s p.2.1)
lemma res0 {m b r:ℝ}{c:Cy m b}(s:SJet c r) (g:Germ c s.T):
  residual s g (m,0,s.T)=0:=by
 simp only[residual,base_zero,g.value _ s.posT.le,s.period,sub_self,map_zero]
lemma differential {m b r:ℝ}{c:Cy m b}(s:SJet c r) (g:Germ c s.T):
  ∃D:(ℝ×Z)→L[ℝ] Z,HSFD (residual s g) D (m,0,s.T)∧
  ∀(y:Sec) (t:ℝ),D (0,y,t)=s.e (s.D (s.e.symm (y,0),0))+(0,t)-(y,0):=by
 let a:ℝ×Z:=(m,0,s.T)
 let i (p:ℝ×Z):=((p.1,base s p.2.1),p.2.2)
 have d:=hasStrictFDerivAt_snd (𝕜:=ℝ) (p:=a)
 have d₁:=(s.e.symm.hasStrictFDerivAt.comp a (d.fst.prodMk
  (hasStrictFDerivAt_const (0:ℝ) a))).add_const (c.state 0)
 have d₂:=((hasStrictFDerivAt_fst (𝕜:=ℝ) (p:=a)).prodMk d₁).prodMk d.snd
 have di:HSFD g.φ g.D (i a):=by
  simp only[i,a,base_zero]
  exact g.deriv
 have d₃:=s.e.hasStrictFDerivAt.comp a ((di.comp (f:=i) a d₂).sub d₁)
 refine⟨_,d₃,?_⟩
 intro y t
 change s.e (g.D ((0,s.e.symm (y,0)),t)-s.e.symm (y,0))=_
 rw[g.fixed s,map_sub,s.e.apply_symm_apply,
  show(s.e.symm (y,0),t)=(s.e.symm (y,0),(0:ℝ))+((0:St),t) by simp,
  map_add,map_add,g.time s]
lemma rigid {m b r:ℝ}{c:Cy m b}(s:SJet c r)
  (hr:1< r) (hdet:s.A*s.D₀-s.B*s.C<1)
  (y:Sec) (h:Trv.block s.A s.B s.C s.D₀ y=y):y=0:=by
 have nz:(s.A-1)*(s.D₀-1)-s.B*s.C≠0:=by
  intro eq
  have f:(r-1)*(r-(s.A*s.D₀-s.B*s.C))=0:=by
   linear_combination s.root-r*eq
  exact(mulP (subP.mpr hr) (subP.mpr (hdet.trans hr))).ne' f
 apply Trv.invertible nz
 rw[map_zero]
 have h₁:=argEq Prod.fst h
 have h₂:=argEq Prod.snd h
 change s.A*y.1+s.B*y.2=y.1 at h₁
 change s.C*y.1+s.D₀*y.2=y.2 at h₂
 change((s.A-1)*y.1+s.B*y.2,s.C*y.1+(s.D₀-1)*y.2)=((0,0):Sec)
 exact Prod.ext (by dsimp; linarith only[h₁]) (by dsimp; linarith only[h₂])
lemma returns {m b r:ℝ}{c:Cy m b}(s:SJet c r) (g:Germ c s.T)
  (hr:1< r) (hdet:s.A*s.D₀-s.B*s.C<1):
  ∃(p:ℝ→St) (τ:ℝ→ℝ),p m=c.state 0∧τ m=s.T∧
   CtAt p m∧CtAt τ m∧∀ᶠ x in 𝓝 m,g.φ ((x,p x),τ x)=p x:=by
 obtain⟨D,hD,eq⟩:=differential s g
 let A:=D∘L .inr ℝ ℝ Z
 have inj:Injective A:=by
  apply(injective_iff_map_eq_zero A).mpr
  rintro⟨y,t⟩ h
  change D (0,y,t)=0 at h
  rw[eq,subEq] at h
  have h₁:=argEq Prod.fst h
  simp only[Prod.fst_add,s.transverse,addZ] at h₁
  have hy:=rigid s hr hdet y h₁
  subst y
  change s.e (s.D (s.e.symm 0,0))+(0,t)=(0,0) at h
  rw[map_zero] at h
  change s.e (s.D 0)+(0,t)=(0,0) at h
  rw[map_zero,map_zero,zeroAdd] at h
  exact h
 have sur:=(LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mp inj
 have hi:A.IsInvertible:=
  ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩
 let u:=hD.implicitFunctionOfProdDomain hi
 have hu:u m=(0,s.T):=
  (hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.mp rfl
 have cu:CtAt u m:=(hD.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).continuousAt
 have cb:Cts (base s):=by unfold base; fun_prop
 refine⟨λ x↦base s (u x).1,λ x↦(u x).2,?_,?_,cb.continuousAt.comp cu.fst,cu.snd,?_⟩
 ·simp only[hu,base_zero]
 ·simp only[hu]
 filter_upwards[hD.eventually_apply_implicitFunctionOfProdDomain hi] with x hx
 rw[res0] at hx
 exact subEq.mp (s.e.injective (hx.trans (map_zero s.e).symm))
end Germ
open Sh.Witness Perron
lemma transported {m b T:ℝ}{c:Cy m b}(g:Germ c T)
  (L:LinearIVP b) (w:St):
  ∃v:(ℝ×St)→ℝ→St,
   (∀ᶠ q in 𝓝 (m,c.state 0),v q 0=w∧
    ∀t,0≤t→HD (v q) (minor b (g.φ (q,t)).1 (v q t)) t)∧
   ∀t,0<t→CtAt (λ z:(ℝ×St)×ℝ↦(g.φ z,v z.1 z.2))
     ((m,c.state 0),t):=by
 let valid (q:ℝ×St):=Fwd q.1 b (λ t↦g.φ (q,t))∧g.φ (q,0)=q.2
 have hl (q:ℝ×St):∃v:ℝ→St,valid q→
   v 0=w∧∀t,0≤t→HD v (minor b (g.φ (q,t)).1 (v t)) t:=by
  by_cases hq:valid q
  ·obtain⟨v,hv,hi⟩:=L (λ t↦(g.φ (q,t)).1)
    (λ t ht↦(hq.1 t ht).continuousAt.fst.continuousWithinAt) w
   exact⟨v,λ _↦⟨hi,hv⟩⟩
  ·exact⟨0,λ h↦False.elim (hq h)⟩
 choose v hv using hl
 refine⟨v,g.solves.mono hv,?_⟩
 intro s hs
 let a:=((m,c.state 0),s)
 let r:Set ((ℝ×St)×ℝ):={z | valid z.1∧z.2∈Icc 0 (s+1)}
 have hr:r∈𝓝 a:=by
  have hf:Tendsto Prod.fst (𝓝 a) (𝓝 (m,c.state 0)):=continuousAt_fst.tendsto
  have ht:Tendsto Prod.snd (𝓝 a) (𝓝 s):=continuousAt_snd.tendsto
  exact inter_mem (hf.eventually g.solves) (ht.eventually (Icc_mem_nhds hs (lt_add_one s)))
 let F (z:(ℝ×St)×ℝ) (t:ℝ):E:=(z.1.1,g.φ (z.1,t),v z.1 t)
 have runs (z) (hz:z∈r):Sh.Aug.Runs (dyn b) (F z):=
  λ t ht↦(dConst t z.1.1).prodMk
   ((hz.1.1 t ht).prodMk ((hv z.1 hz.1).2 t ht))
 have hi:CtOn (λ z↦F z 0) r:=by
  have hc:Cts (λ z:(ℝ×St)×ℝ↦(z.1.1,z.1.2,w)):=by fun_prop
  apply hc.continuousOn.congr
  intro z hz
  simp only[F,hz.1.2,(hv z.1 hz.1).1]
 have hc:=Sh.Aug.joint (lip b) runs hi cSnd (λ _ hz↦hz.2)
 exact hc.snd.continuousAt hr
lemma expands {m b T r:ℝ}{c:Cy m b}(hb:0<b) (hb':b<1)
  (hT:0<T) (hr:1< r) (z:HG.Minors b T r c.x):
  ∃w:St,Pos w∧∀f:ℝ→St,f 0=w→
   (∀t,0≤t→HD f (minor b (c.x t) (f t)) t)→Pos (f T-w):=by
 let V:ℝ→St:=λ t↦(z.x t,z.n t,z.r t)
 have hc:Cts c.x:=
  contIff.mpr λ t↦(c.eqs.2.1 t).1.continuousAt
 have hd (t:ℝ):HD V (minor b (c.x t) (V t)) t:=by
  obtain⟨x,y,u⟩:=z.eqs t
  exact x.prodMk (y.prodMk u)
 have hv:0≤V 0:=⟨(z.pos 0).1.le,(z.pos 0).2⟩
 have hn:V 0≠0:=λ e↦(z.pos 0).1.ne' (argEq Prod.fst e)
 have he:V T=r•V 0:=by
  obtain⟨x,y,u⟩:=z.per 0
  rw[zeroAdd] at x y u
  exact Prod.ext x (Prod.ext y u)
 have hp:Pos (V T):=
  FloqP.positive hb hb' (λ t↦(c.eqs.1 t).1) V (λ t _↦hd t) hv hn T hT
 have hw:Pos (V 0):=by
  have h:=hp.smul (inv_pos.mpr (zeroLt.trans hr))
  rwa[he,inv_smul_smul₀ (zeroLt.trans hr).ne'] at h
 refine⟨V 0,hw,?_⟩
 intro f h0 df
 have eq:f T=V T:=minor_eqOn hc (T:=T)
  (λ t ht↦df t ht.1) (λ t _↦hd t) h0 (rightIcc.mpr hT.le)
 rw[eq,he]
 simpa only[sub_smul,one_smul] using hw.smul (subP.mpr hr)
lemma failure_of_growth {m b T:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:Cy m b) (hT:0<T)
  (hp:∀t,c.x (t+T)=c.x t∧c.v (t+T)=c.v t∧c.a (t+T)=c.a t)
  (v:ℝ→St)
  (dv:∀t,0≤t→HD v (minor b (c.x t) (v t)) t)
  (h₀:Pos (v 0)) (hg:Pos (v T-v 0)):∃r,cycles b m r∧1≤r:=by
 have hc:Cts c.x:=
  contIff.mpr λ t↦(c.eqs.2.1 t).1.continuousAt
 have hA:=trPos hb hb' (λ t↦(c.eqs.1 t).1) hc hT
 obtain⟨r,w,_,hw,he⟩:=Perron.eigen hA
 have ev:transM b c.x T (v 0)=v T:=
  minor_eqOn hc (T:=T) (λ t _↦trD b hc (v 0) t)
   (λ t ht↦dv t ht.1) (tr0 b hc (v 0)) (rightIcc.mpr hT.le)
 have hr:=dominates hA hw he h₀ (by exact ev.symm▸hg)
 apply FloqP.read hm hb hb' c hT hp hr.le (λ t↦transM b c.x t w)
  (λ t _↦trD b hc w t)
 ·rw[tr0 b hc]; exact hw.nonneg
 ·rw[tr0 b hc]; exact hw.ne_zero
 rw[tr0 b hc]; exact he
lemma persists {m b r:ℝ}{c:Cy m b}(hm:1<m) (hb:0<b) (hb':b<1)
  (L:LinearIVP b) (s:SJet c r) (g:Germ c s.T)
  (hr:1< r) (hdet:s.A*s.D₀-s.B*s.C<1) (z:HG.Minors b s.T r c.x)
  (q:ℝ) (hq:0<q) (hlo:c.x q<c.x 0):
  ∀ᶠ x in 𝓝 m,∃r',cycles b x r'∧1≤r':=by
 obtain⟨p,τ,hp,hτ,cp,cτ,ret⟩:=g.returns s hr hdet
 obtain⟨w,hw,grow⟩:=expands (c:=c) hb hb' s.posT hr z
 obtain⟨v,hv,hc⟩:=transported g L w
 let i (x:ℝ):=(x,p x)
 have ci:CtAt i m:=cAtId.prodMk cp
 have hi:i m=(m,c.state 0):=by simp only[i,hp]
 have ti:Tendsto i (𝓝 m) (𝓝 (m,c.state 0)):=hi▸ci.tendsto
 have cf:CtAt (λ x↦(g.φ (i x,q)).1) m:=by
  have h:CtAt (λ z:(ℝ×St)×ℝ↦(g.φ z).1) (i m,q):=by
   rw[hi]
   exact(hc _ hq).fst.fst
  exact h.comp (f:=λ x↦(i x,q)) (ci.prodMk cAtC)
 have low:∀ᶠ x in 𝓝 m,(g.φ (i x,q)).1<(p x).1:=
  cf.eventually_lt cp.fst (by simp only[hi,hp,g.value _ hq.le]; exact hlo)
 have cv:CtAt (λ x↦v (i x) (τ x)-w) m:=by
  have h:CtAt (λ z:(ℝ×St)×ℝ↦v z.1 z.2) (i m,τ m):=by
   rw[hi,hτ]
   exact(hc _ s.posT).snd
  exact(h.comp (f:=λ x↦(i x,τ x)) (ci.prodMk cτ)).sub cAtC
 have hvg:Pos (v (i m) (τ m)-w):=by
  rw[hi,hτ]
  refine grow _ hv.self_of_nhds.1 ?_
  intro t ht
  have d:=hv.self_of_nhds.2 t ht
  rw[g.value t ht] at d
  exact d
 have start:∀ᶠ x in 𝓝 m,0<(p x).1:=
  cAtC.eventually_lt cp.fst (by rw[hp]; exact(c.eqs.1 0).1)
 have finish:∀ᶠ x in 𝓝 m,0<τ x:=
  cAtC.eventually_lt cτ (by rw[hτ]; exact s.posT)
 filter_upwards[ltNhd hm,ti.eventually g.solves,ti.eventually hv,ret,low,
  hvg.eventually (f:=λ x↦v (i x) (τ x)-w) cv,start,finish] with x hx hf hvx he hl hg h₀ hT
 obtain⟨d,hdi,hdp⟩:=Sh.extend_return hb hb' hf.1
  (by rw[hf.2]; exact h₀) hT hq (he.trans hf.2.symm) (by rw[hf.2]; exact hl)
 have eq:=hf.1.eq_on (show Fwd x b d.state from λ t _↦d.deriv t) hdi.symm
 apply failure_of_growth hx hb hb' d hT hdp (v (i x))
 ·intro t ht
  have d':=hvx.2 t ht
  rw[show g.φ (i x,t)=d.state t from eq t ht] at d'
  exact d'
 ·rw[hvx.1]; exact hw
 rw[hvx.1]
 exact hg
lemma crest {m b r:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (h:cycles b m r):
  ∃(c:Cy m b) (T q:ℝ),Sh.fund c T∧c.v 0=0∧m<c.x 0∧
   0<q∧c.x q<c.x 0∧Nonempty (HG.Minors b T r c.x):=by
 obtain⟨c,T,hT,⟨z⟩⟩:=h
 obtain⟨o,d,hL,ho,hx,_⟩:=Sh.to_crest hm hb hb' c hT
 let a:Cy m b:=⟨o.X,o.v,o.a,o.scalar hb⟩
 obtain⟨s,hs⟩:=a.above hb hb'
 have high:m< o.X 0:=hs.trans_le (o.peak s)
 obtain⟨q,hq,hlo⟩:=o.witness hb hb'
 have low:=hlo.trans_lt (hm.trans high)
 have pos:=lt_of_le_of_ne hq.1 (λ e↦low.ne (by rw[e]))
 refine⟨a,o.T,q,⟨o.posT,λ t↦⟨o.px t,o.pv t,o.pa t⟩,hL⟩,?_,high,pos,low,?_⟩
 ·change m-o.Y 0=0
  rw[o.start,sub_self]
 ·change Nonempty (HG.Minors b o.T r o.X)
  rw[ho,funext hx]
  exact⟨z.translate d⟩
lemma germ {m b T:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (c:Cy m b) (ht:0<T):Nonempty (Germ c T):=by
 obtain⟨φ,D,h,d⟩:=PhFlow.joint (c:=c) hm hb hb' ht
 exact⟨⟨φ,D,h,d⟩⟩
lemma up {b:ℝ}(hb:0<b) (hb':b≤1/2):
  UpCharts (cycles b):=by
 intro m r hm h hr
 have hb₁:b<1:=by linarith only[hb']
 obtain⟨c,T,q,hT,hv,hx,hq,hlo,⟨z⟩⟩:=crest hm hb hb₁ h
 have ha:=((Cone.crest hm hb hb₁ c.eqs hv).resolve_left (λ h↦hx.not_ge h.1.le)).2
 obtain⟨j⟩:=PhFlow.jet hm hb hb₁ hT
 obtain⟨s,hs,hd,_⟩:=ExtS.spectral_at hb hb' hT hv ha.ne z j
 obtain⟨g⟩:=germ hm hb hb₁ c s.posT
 have det:s.A*s.D₀-s.B*s.C<1:=
  hd.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT.1))
 have hz:HG.Minors b s.T r c.x:=hs.symm▸z
 have he:=persists hm hb hb₁ (minor_forward b) s g hr det hz q hq hlo
 obtain⟨x,⟨u,hu⟩,hgt⟩:=
  ((he.filter_mono (nhdsWithin_le_nhds (s:=Ioi m))).and selfNhd).exists
 exact⟨x,u,hgt,hu⟩
lemma trough {m b r:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (h:cycles b m r):
  ∃(d:Cy m b) (T:ℝ),Sh.fund d T∧d.v 0=0∧
   0<d.a 0∧Nonempty (HG.Minors b T r d.x):=by
 obtain⟨c,T,hT,⟨z⟩⟩:=h
 obtain⟨o,k,_,_,hx,_⟩:=Sh.to_crest hm hb hb' c hT
 obtain⟨q,_,hlo⟩:=o.witness hb hb'
 have px:Per c.x T:=λ t↦(hT.2.1 t).1
 obtain⟨s,_,hd,_,hmin⟩:=Phase.extrema (v:=λ t↦c.v t*c.x t) px hT.1
  (λ t↦(c.eqs.2.1 t).1)
 have hv:=(mulEq.mp hd).resolve_right (c.eqs.1 s).1.ne'
 have low:c.x s<m:=(hmin (q+k)).1.trans_lt
  ((hx q).symm.trans_lt (hlo.trans_lt hm))
 have ha:=((Cone.crest hm hb hb' c.eqs hv).resolve_right (λ e↦low.not_gt e.1)).2
 let X:=Phase.move s c.x
 let V:=Phase.move s c.v
 let A:=Phase.move s c.a
 have per:∀t,X (t+T)=X t∧V (t+T)=V t∧A (t+T)=A t:=by
  intro t
  simp only[X,V,A,Phase.move,addRC t T s]
  exact hT.2.1 (t+s)
 have eq:SC m b b 1 (1-b) X V A:=by
  obtain⟨pos,der,_,i,j,h⟩:=c.eqs
  refine⟨λ t↦pos (t+s),?_,⟨T,hT.1,per⟩,i-s,j-s,?_⟩
  ·intro t
   obtain⟨x,y,z'⟩:=der (t+s)
   exact⟨x.comp_add_const _ _,y.comp_add_const _ _,z'.comp_add_const _ _⟩
  ·simpa only[X,V,A,Phase.move,subAdd] using h
 let d:Cy m b:=⟨X,V,A,eq⟩
 refine⟨d,T,⟨hT.1,per,?_⟩,?_,?_,⟨z.translate s⟩⟩
 ·intro S hS p
  apply hT.2.2 S hS
  intro t
  change ∀u,X (u+S)=X u∧V (u+S)=V u∧A (u+S)=A u at p
  simpa only[X,V,A,Phase.move,show t-s+S+s=t+S by ring,subAdd] using p (t-s)
 ·change c.v (0+s)=0
  rw[zeroAdd,hv]
 ·change 0<c.a (0+s)
  rw[zeroAdd]
  exact ha
lemma read_return {b m T X a:ℝ}(hm:1<m) (hb:0<b) (hb':b<1)
  (hT:0<T) (hp:PosS m b (X,0,a)) (ha:0<a)
  (he:flow b m (X,0,a) T=(X,0,a))
  (hr:1<(Perron.eig (transfer b m (X,0,a) T)).1):
  ∃r:ℝ,cycles b m r∧1≤r:=by
 let p:St:=(X,0,a)
 let f:=flow b m p
 obtain⟨hf,hi⟩:=flowEx hm hb hb' hp
 have change_point:∃s,0<s∧f s≠f 0:=by
  by_contra! h
  have eq:f=ᶠ[𝓝 T] λ _↦f 0:=
   (ltNhd hT).mono λ t ht↦h t ht
  have d:HD f 0 T:=(dConst T (f 0)).congr_of_eventuallyEq eq
  have e:=(hf T hT.le).unique d
  rw[he] at e
  exact ha.ne' (argEq (λ u:St↦u.2.1) e)
 obtain⟨s,hs,hn⟩:=change_point
 obtain⟨d,hd,per⟩:=Sh.extend_different hb hb' hf (by rw[hi]; exact hp.1)
  hT hs (he.trans hi.symm) hn
 have eq:=hf.eq_on (show Fwd m b d.state from λ t _↦d.deriv t) hd.symm
 let w:=(eig (transfer b m p T)).2
 obtain⟨_,hw,_,ev⟩:=eig_spec (trStrong hm hb hb' hp hT)
 apply FloqP.read hm hb hb' d hT per hr.le (λ t↦transfer b m p t w)
 ·intro t ht
  have dz:=transferD hf w ht
  rw[eq t ht] at dz
  exact dz
 ·rw[transfer_zero hf]
  exact hw.nonneg
 ·rw[transfer_zero hf]
  exact hw.ne_zero
 rw[transfer_zero hf]
 exact ev
lemma compact {lo b:ℝ}(hl:1<lo) (hb:0<b) (hb':b≤1/2):
  Cpct (FailG (cycles b) lo):=by
 have hb₁:b<1:=by linarith only[hb']
 refine Sh.Witness.compact hl hb hb' ?_ (minor_forward b) ?_
 ·exact λ m x z hm hx hz↦⟨_,flowSol hb hb₁ m x z hm hx hz⟩
 intro m T ρ hm c hT hp hr v dv h₀ hn he
 exact FloqP.read hm hb hb₁ c hT hp hr v dv h₀ hn he
end Ascend
end
section
open Function Filter Topology Bsn RoundNine
open scoped ContDiff
namespace RoundTen
lemma neutral {b m:ℝ}(hb:0<b) (hb':b≤1/2) (hm:1<m)
  (h:cycles b m 1):∃x r,m<x∧cycles b x r∧1≤r:=by
 have hb₁:b<1:=by linarith only[hb']
 have upper:m≤11*(1-b):=
  leNot λ e↦(lt_irrefl _) (high hb hb' m 1 e.le h)
 obtain⟨c,T,hT,v0,a0,⟨w⟩⟩:=Ascend.trough hm hb hb₁ h
 obtain⟨M,X,a,L,hm0,hx0,ha0,hl0,cm,cx,ca,cl,dx,hz⟩:=
  Neutral.branch hm hb hb' hT v0 a0 w
 subst m
 subst T
 let R:=λ s↦(Perron.eig (transfer b (M s) (X s,0,a s) (L s))).1
 have hi:c.state 0=(X 0,0,a 0):=by simp only[Cy.state,hx0,ha0,v0]
 have hr:R 0=1:=by
  have e:=identify c hm hb hb₁ hT w
  rw[hi] at e
  exact e
 have ha:0<a 0:=ha0.symm▸a0
 obtain⟨f,⟨adj⟩,primitive⟩:=build_family M X a L hb hb' cm cx ca cl dx ha hz hr c hi hT
 obtain⟨θ,hθ⟩:=adj.factor
 have hM:HD M 0 0:=by
  simpa only[hr,sub_self,mulZ] using
   (show HD M (θ 0*(1-R 0)) 0 from hθ.self_of_nhds.2)
 have smooth:CDAt ℝ ∞ R 0:=by
  have input:CDAt ℝ ∞ (λ s↦(M s,(X s,(0:ℝ),a s),L s)) 0:=
   cm.prodMk ((cx.prodMk (contDiffAt_const.prodMk ca)).prodMk cl)
  exact((smooth_eigenpair hm hb hb₁ hz.self_of_nhds.2.2.1 hT.1).comp 0 input).fst
 have hR:=(smooth.differentiableAt (by simp)).hasDerivAt
 have two:=Cone.two hm hb hb₁ (f.cycle rfl) f.posT
  (λ t↦⟨f.perX.base_per t,f.perv.base_per t,f.pera.base_per t⟩) primitive
 have neg:=sign hb hb' hm upper (f.raw hM hR rfl hr) two (λ _↦rfl)
 let C:=λ x r:ℝ↦1< r→∃u,cycles b x u∧1≤u
 have link:∀ᶠ t in 𝓝 (0:ℝ),C (M t) (R t):=by
  filter_upwards[hz,ca.continuousAt.eventually (ltNhd ha)] with t H ht
  exact Ascend.read_return H.1 hb hb₁ H.2.1 H.2.2.1 ht H.2.2.2
 obtain⟨x,r,hx,H,hr'⟩:=higher_detached (m:=M 0) (C:=C)
  ⟨M,R,θ,_,rfl,hr,hR,neg,link.and hθ⟩
 obtain⟨u,hu,hu'⟩:=H hr'
 exact⟨x,u,hx,hu,hu'⟩
lemma strict {m b r:ℝ}(hm:1<m) (hb:0<b) (hb':b≤1/2)
  (h:cycles b m r):r<1:=by
 by_contra! hr
 exact no_failure_of_neutral (Ascend.up hb hb') (λ _↦neutral hb hb') hm
  (Ascend.compact hm hb hb') ⟨m,leR,r,h,hr⟩
lemma attracts {m b:ℝ}(hm:1<m) (hb:0<b) (hb':b≤1/2)
  (c:Cy m b):Attracts c:=by
 have hb₁:b<1:=by linarith only[hb']
 obtain⟨r,hr,st⟩:=ExtS.stability hm hb hb' (multiplier hb hb₁)
  (λ _ _ hT _ _↦PhFlow.jet hm hb hb₁ hT) c
 exact st (strict hm hb hb' hr)
lemma ordered {m b:ℝ}(hm:1<m) (hb:0<b) (hb':b≤1/2):
  Reduced m b:=
 ordered_of_attracts hm hb (by linarith only[hb']) (attracts hm hb hb')
end RoundTen
lemma proof:(type_of% @Bio.wilhelm_heinrich_oscillator_unique_limit_cycle.statement):=by
 rw[project_iff_ordered]
 exact λ _ _ hm hb hb'↦RoundTen.ordered hm hb hb'
end
end Bio.wilhelm_heinrich_oscillator_unique_limit_cycle
end
