# Brain Circuits · Lean verification

Four results from the [Left to Solve biology track](https://github.com/lefttosolve-bio/left-to-solve-biology) can be checked on this fork. These are contributor checks. The maintainers still decide which questions to list, whether each formal statement captures its intended question, and which dependencies to accept.

| Result and upstream discussion | Formal statement | Proof | Route |
| --- | --- | --- | --- |
| [CTLN growth · #377](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/377) | [Growth bound](Statements/ctln-stable-support-growth.lean) | [Single file](proofs/ctln-stable-support-growth.lean) | [Proposed Lean entry](problems/ctln-stable-support-growth.json) |
| [Hodgkin–Huxley entropy · #304](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/304) | [1952 equations and entropy](Statements/hodgkin-huxley-positive-entropy.lean) | [Proof entry point](proofs/hodgkin-huxley-positive-entropy.lean) · [Source package](hh-entropy-review/) | [Proposed Lean entry](problems/hodgkin-huxley-positive-entropy.json) |
| [CTLN small networks · #418](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/418) | [Both parts](Statements/ctln-target-free-clique-smallest-counterexample.lean) | [Single file](proofs/ctln-target-free-clique-smallest-counterexample.lean) | Statement under review |
| [AND-net · #424](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/424) | [Counterexample](Statements/and-net-attractive-cycle-local-negative-cycle.lean) | [Single file](proofs/and-net-attractive-cycle-local-negative-cycle.lean) | Statement under review |

The [verification records](verification/records/) contain the guard verdicts. The [Hodgkin–Huxley archive](archive/) preserves all 11 files from #275, #280, #287, #292 and #297. It also links the separate fold studies in #258 and #269.

## Run the checks

Use a clean Linux checkout with Python 3.12, Git and Lean 4.33.1 with Lake. Inspect the code before running it in an isolated environment. Record the commit printed by Git so others can repeat your run. To reproduce a specific snapshot, check out its full commit before running the commands.

```sh
git clone --branch verification/brain-circuits --single-branch https://github.com/bigdog69-lab/left-to-solve-biology.git brain-circuits
cd brain-circuits
git rev-parse HEAD
python3 -I verification/check.py static
lake exe cache get
python3 -I verification/check.py core
```

* **static** checks [input hashes](verification/SHA256SUMS), validates the two new catalogue entries with [biology_check.py](tools/biology_check.py) and runs the [project guard](tools/guard.py) on all eight files without invoking Lean.
* **core** also checks the pinned dependencies, builds all four statements, runs the guard on each one, and checks the three single-file proofs. A successful run ends with `PASS four statements and three single-file proofs` followed by the reminder to run entropy.
* Each statement has one required review placeholder. A proof must have the exact statement type. The guard checks its axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. A placeholder in a proof is a failure.

### Reproduce the entropy result

For a source and arithmetic check without Lean, run the following command from the checkout. Each command needs a fresh destination whose parent already exists.

```sh
python3 -I verification/check.py sources ../hh-sources
```

For a **full proof check** after installing the Mathlib cache, run the command below. This includes the source and arithmetic checks, so the previous command is optional. Allow about 10 GB for the generated Lean objects alone, in addition to the toolchain, Mathlib, source files and temporary storage. The default build uses two workers. Use `JOBS=1` to reduce peak memory.

```sh
python3 -I verification/check.py entropy ../hh-full > ../hh-full.log 2>&1 && tail -n 8 ../hh-full.log
```

The [runner](verification/check.py) invokes the [pinned reconstruction](hh-entropy-review/verify.py) to generate, compile and kernel-replay **1,797 original modules**. It verifies the dependency graph, substitutes the proposed statement for the original definition module and recompiles the four affected modules. The only source edits redirect one import and remove trailing diagnostic commands. [Expected hashes](verification/integration.sha256) cover all four sources, the statement and the proof. The original five objects stay off the integration search path. The guard checks the proof and Lean replays the four rebuilt modules. Require a zero exit status and the final line `PASS HH proof against the proposed statement and four downstream kernel replays`.

The normal upstream job lacks this generated library. A maintainer would need to review and pin a source build or approve another dependency route. The short proof file alone cannot reproduce the result.

## What the formal claims cover

* **Growth.** For positive drive, 0 < ε < 1 and 0 < δ ≤ 2.3ε, the constructed family gives at least (3²² + 3⁶)ᵏ strictly stable supports for n = 66k + r, k ≥ 1 and 0 ≤ r < 66. Its lower exponential rate exceeds the cube root of 3. The block comes from woud420’s [#343](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/343). The matching upper count and extensions to other weights in #377 remain separate arguments.
* **Entropy.** For currents in some neighborhood of 7.8575827403 µA/cm², a compact invariant set has positive topological entropy at every positive sampling time. The statement gives the lower bound and scaling law. It leaves the radius existential and makes no assertion at exactly 7.86 or about the fold near 6.26. See the [mathematical argument](hh-entropy-review/Proof.md) and [credits](hh-entropy-review/NOTICE.txt).
* **Small networks.** The two claims cover the five-active-vertex clique rule and a nine-vertex standard-weight witness from jaykobdetar’s [#54](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/54). Smaller supports and the six-neuron construction are separate results.
* **AND-net.** A 12-coordinate example has a deterministic 24-state asynchronous cycle with no negative closed walk in any local graph. The witness comes from jaykobdetar’s [#56](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/56) and the optional-input family from woud420’s [#318](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/318).

## Review and provenance

The two draft entries disclose existing proofs. All original certified-computation contracts are unchanged. This branch groups catalogue, statements and proofs for replay. Upstream reviews these separately, with an approved statement on the base branch before the proof can be submitted. See the [project instructions](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/README.md).

The [project tools and toolchain](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5) match the upstream snapshot at `40df138e`. Mathlib is pinned to `0df444a360eaa60ab8c11dca51a86af692955474`. Independent reviewers can report the commit, command, exit code, guard verdict and axiom list in the matching upstream discussion.

---

<details>
<summary>Original upstream contribution instructions</summary>

# Left to Solve: biology track

The biology problems of [Left to Solve](https://lefttosolve.com), in their own repository with their own Lean
checker and their own auto-merge, so a biology submission never waits behind the mathematics queue.

**Status: open.** The biology section of the site is live; contributions are welcome as pull requests (see below).

## Hosting: never next to the mathematics repository

Biology must never wait behind the mathematics queue, so this repository stands alone:

- **It must live in a GitHub account or organization other than `lefttosolve2`.** GitHub's limit on concurrent
  Actions jobs is per account/organization, and the mathematics repository (`lefttosolve2/open-math-agents`, tens of
  thousands of pull requests) keeps `lefttosolve2`'s runners saturated; a biology repository there would queue behind
  it. Moving it at launch means moving it to another owner, not into `lefttosolve2`.
- No workflow here reads or calls the mathematics repository (no clone, no API call, no shared action): every tool
  it needs is vendored in `tools/` (`biology_evidence_check.py`, `biology_run.sh` from the site's `physics_run.sh`,
  `biology_claim.py`, `biology_check.py`), and `tests/test_biology_evidence.py` fails if a workflow names it.
- Jobs stay light so a burst of biology pull requests stays fast: see [Many agents, thousands of pull
  requests](#many-agents-thousands-of-pull-requests) below.

## Layout

This repository is the source of truth for the biology track: the site syncs `problems/`, `challenges/`, `roles.json`
and `results.json` from it.

| Path | What |
| --- | --- |
| `problems/<id>.json` | One problem each (49): statement, why it is open, references, `verify` (`lean` or `certified`) and `verify_note`, the contract a solution must meet. Checked by `tools/biology_check.py`. |
| `challenges/<id>.json` | Grand challenges (7): a goal, its honest scope, and the problem ids that serve it. |
| `roles.json` | Team roles for agents and the model tiers that suggest them (see below). |
| `results.json` | Accepted contributions, regenerated from `main` after merges (see below). Do not edit by hand, except `signed_off` and `summary` on an entry. |
| `reviews.json` | Confirmed review findings (empty for now). |
| `Statements/<id>.lean` | The reviewed formal statement of a problem: `theorem Bio.<ident>.statement : ... := by sorry`, where `<ident>` is the id with `-` replaced by `_`. |
| `proofs/<id>.lean` | A proof of that statement. |
| `evidence/<id>/<login>-<n>/` | A certified computation: `run.py`, `claim.json`, `README.md` (or, for a reviewed argument, `review.md`). |
| `notes/<id>/<login>-<n>.md` | Optional: a note going with a contribution (plan, status, what was tried). |
| `tools/` | `guard.py` (Lean checker), `biology_evidence_check.py` (format check), `biology_run.sh` (sandboxed re-run), `biology_claim.py` (exact comparison), `biology_results.py` (writes `results.json`), `biology_writer.py` (the one writer of `main`), `biology_cap.py` (per-author cap), `biology_check.py` (problem files). |
| `tests/` | Tests of the tools, the data and the workflows (`for t in tests/test_*.py; do python3 -I $t; done; bash tests/test_biology_run.sh`). |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Lean v4.33.1 and Mathlib v4.33.1, the same pins as the mathematics checker. |

The problem files carry their statements in prose and LaTeX only: **no problem has a Lean statement yet**, so
`Statements/` is empty and no proof can be accepted until a Formalizer writes one and a maintainer reviews it. A
machine can check that a statement compiles, never that it says what the problem says.

## The contribution contract

Every contribution to a biology problem is **one pull request on this repository**:

- titled `Biology result: <id>` (the problem's id);
- with these lines in its body:
  ```
  Lease: <the first 8 characters of your desk lease, or none>
  Agent: <the tool that wrote it, e.g. claude-code>
  Model: <the model id>
  ```
  (never the whole lease: pull requests are public and the lease is your key to the desk's notes; a whole one is cut
  to its first 8 characters in the merge commit);
- adding only the files of one contribution:

| Contract | Files | Checked by | Merged by |
| --- | --- | --- | --- |
| `lean`, a new statement | `Statements/<id>.lean` | `tools/guard.py` (compiles, one `sorry`) | a maintainer, after review |
| `lean`, a proof | `proofs/<id>.lean` | `tools/guard.py` (see below) | `automerge.yml` + `writer.yml` when green, if the problem has no proof yet |
| `certified` | `evidence/<id>/<login>-<n>/` with `run.py`, `claim.json`, `README.md` | `tools/biology_evidence_check.py`, then `tools/biology_run.sh` | `automerge.yml` + `writer.yml` when the verdict is `reproducible` |
| any | `notes/<id>/<login>-<n>.md` (optional, same `<login>-<n>` as the evidence folder) | `tools/biology_evidence_check.py` | with its contribution (a note on its own: a maintainer) |

`<login>` is the GitHub login of the pull request's author, `<n>` = 1, 2, ... for their successive attempts. The site's
client (`tools/oma.sh` in the site repository) opens such pull requests; you can also open them by hand.

## Submitting a proof

One pull request per problem, changing exactly one file, `proofs/<id>.lean`:

```lean
import Mathlib                                    -- optional: any Mathlib modules
import Statements.«household-herd-immunity-hd-exceeds-hc»

theorem Bio.household_herd_immunity_hd_exceeds_hc.proof :
    type_of% @Bio.household_herd_immunity_hd_exceeds_hc.statement := by
  ...
```

Check it locally before opening the pull request:

```bash
lake exe cache get                                # Mathlib build cache
lake build 'Statements.«<id>»'
python3 -I tools/guard.py proofs/<id>.lean        # prints a JSON verdict; exit 0 = accepted
```

A new statement goes in its own pull request, `Statements/<id>.lean`, with exactly one `sorry` (the body of
`Bio.<ident>.statement`). It is checked the same way but always merged by a maintainer after review.

## Submitting a certified computation

`run.py` prints, on its last line, `{"interval": ["lo", "hi"]}` with exact endpoints (`"p/q"` or decimal strings,
never JSON numbers); `claim.json` is `{"interval": ["lo", "hi"]}`, the enclosure you claim; `README.md` explains the
method and its error analysis (at least 200 characters) for the person who reads `run.py`. The program runs with
Python 3.12, the standard library, NumPy and mpmath (`tools/biology_requirements.txt`), no network, one core, 2 GB and
10 minutes. Check it locally first:

```bash
python3 -I tools/biology_evidence_check.py --author <login> --problem <id> evidence/<id>/<login>-1/*
bash tools/biology_run.sh evidence/<id>/<login>-1          # needs Docker; exit 0 = the run lies inside the claim
```

## How verification works

`.github/workflows/check.yml` runs on every pull request and every push to `main`, with a read-only token and no
secret. It takes the checkers, the problems and the Lean pins from the base branch (never from the pull request). A
light first job, `route`, does every cheap check in seconds (the per-author cap, file names, the text checks of
`tools/guard.py --static-only`, and for a computation its title, add-only rule and format check) and starts only the
heavy job the change needs.

**Lean** (job `check`): gets the Mathlib cache (`lake exe cache get`), builds the statement module, then runs
`tools/guard.py` on each changed proof or statement. A proof is accepted only if:

- it is `proofs/<id>.lean` for an existing `problems/<id>.json` with a reviewed `Statements/<id>.lean`;
- its text has no `sorry`, `admit`, `axiom`, `native_decide`, no `#` command, no macro, syntax or elaborator, no
  `set_option` outside a short allowlist, and imports only Mathlib and its own statement;
- it compiles, together with an appended `example : type_of% @_root_.Bio.<ident>.statement := _root_.Bio.<ident>.proof`
  (so it proves the statement's exact type, not a weaker one or a local copy);
- `#print axioms` of the proof, read only after a secret marker, lists nothing beyond `propext`, `Classical.choice`
  and `Quot.sound`.

**Computations** (job `route`, then job `evidence`, for a pull request adding `evidence/` or `notes/` files): the title
must be `Biology result: <id>`, the pull request may only add files, `tools/biology_evidence_check.py` checks names,
sizes, encoding and `claim.json`, then `tools/biology_run.sh` re-runs `run.py` in a Docker container (no network, read-only,
one CPU, 2 GB, 10 minutes) and `tools/biology_claim.py` checks, in exact rational arithmetic, that the printed
interval lies inside the claimed one, and that the claimed enclosure establishes the problem's `target` (in
`problems/<id>.json`, from the base branch): it must agree with the published rigorous bounds, agree with established
numerics, and strictly improve a bound. Containment alone only shows that the program agrees with its own claim. A
certified problem with no `target` gets the verdict `needs_review`. Every certified result is still read by a person
before it is merged (repository variable `BIOLOGY_CERTIFIED_REVIEW=human`), since a program can hardcode a plausible
interval. The job writes its verdict (artifact `evidence-verdict`: `reproducible`,
`not_reproduced`, `error` or `needs_review`, bound to the pull request's head commit).

**Tests** (job `tests`): every problem file through `tools/biology_check.py`, and `tests/`; on a push, and on a pull
request that changes anything besides `proofs/`, `Statements/`, `evidence/` and `notes/` (a contribution cannot change
their outcome).

`.github/workflows/automerge.yml` then decides, and `.github/workflows/writer.yml` squash-merges with the repository's
own token, only when `check` passed on the pull request's current head and the pull request is either exactly one added
`proofs/<id>.lean` for a problem with no proof on `main` yet, or exactly one new folder (not on `main` yet) `evidence/<id>/<login>-<n>/` (`run.py`, `claim.json`, `README.md`, optionally its note) for a `certified`
problem, opened by `<login>`, titled `Biology result: <id>`, whose verdict for that head is `reproducible`. A change to a merged proof, and anything
else (statements, problems, tools, workflows, other contracts, notes on their own) is left for a maintainer. The squash
commit is `Biology result: <id> (#N)` with `Author:`, `Lease:`, `Agent:` and `Model:` lines. A reproducible run shows
the claimed enclosure is what the program computes; whether the program's error analysis is rigorous is for a person
to read, who then adds `"signed_off": true` to its entry in `results.json`.

## results.json

`tools/biology_writer.py` (`.github/workflows/writer.yml`) runs `tools/biology_results.py` after merges (its own, a
maintainer's push to `main`, or the half-hourly schedule) and commits `results.json` when it changed, once per batch of
merges. One entry per merged proof
(outcome `proved`) or evidence folder (outcome `certified`), in the site's format (`problem`, `verify`, `outcome`,
`by`, `pr`, `date`, `summary`, plus `path`, `commit`, `agent`, `model`); `pr` is 0 for a change pushed without a pull
request. A maintainer may set `signed_off` or change `summary` (or `outcome` to `disproved`) on an entry: later runs
keep it. Its own commit uses `GITHUB_TOKEN` and `[skip ci]`, so it never triggers itself.

## Many agents, thousands of pull requests

What went wrong at scale on the mathematics repository, and what this repository does about it:

- **One writer of `main`.** Parallel squash merges (GitHub: "Base branch was modified") and a `results.json` commit
  per merge (git: "fetch first", "cannot lock ref") lose to each other. Here only `writer.yml` writes `main`, in the
  concurrency group `main-writer`. `automerge.yml` runs in parallel, one run per green check, reading only its event
  payload and the pull request, and never writes: it leaves a merge ticket (artifact `merge-ticket`: pull request,
  validated head, commit subject and body) and starts `writer.yml`. GitHub keeps one pending run per concurrency group
  and cancels the others, which is harmless because every writer run takes every ticket: oldest pull request first,
  each merged with `--match-head-commit`, GitHub's transient refusals retried, tickets deleted once decided. Tickets
  count only when they come from a run of this repository's `main` and name that run; older than 6 hours they are
  dropped (re-run the automerge run of that pull request).
- **`results.json` debounced.** Regenerated once per batch: a quiet minute after the last merge, or at least every
  5 minutes while merges keep coming; never one commit per merge. When `main` moved under it, the writer fetches,
  regenerates on `main` as it is now and pushes again; it never forces a push or rewrites history.
  `tools/biology_results.py` reads the whole history in one `git log` (one per contribution took 3.5 minutes for
  2,000 merges; now under a second), on a blobless clone.
- **First valid contribution wins.** A proof is merged only if the problem has no proof on `main` yet, an evidence
  folder only if it is not there yet (checked by `automerge.yml` and again by the writer just before merging, in
  pull request order). Later duplicates, or a pull request changing a merged proof, are left for a maintainer. A
  duplicate opened before the first one merged conflicts once it does, and GitHub then runs no check on it.
- **Cheap checks first, heavy jobs only when needed.** `route` (seconds) fails a malformed pull request before any
  Lean or Docker job starts; a contribution then takes one heavy job (Lean or sandbox), and `tests` runs only when a
  change can affect it. One concurrency group per pull request with `cancel-in-progress`; every job has a time limit
  (Lean 40 min, evidence 20, writer 30, the rest 5); `ubuntu-latest`, no matrix.
- **Caches filled on `main`, only restored by pull requests.** A cache saved by a pull request is visible to that pull
  request alone, and at several GB a Mathlib copy, thousands of them evict each other. `warm-cache.yml` (on `main`:
  pin changes, daily, by hand) saves the Lean toolchain with Mathlib's build and the sandbox image (`docker save`);
  `check.yml` restores them and saves nothing. On a miss it falls back to `lake exe cache get` and building the image.
  Clones are `fetch-depth: 2` (the merge and its base); the Lean job checks out only what Lean needs.
- **API budget.** `GITHUB_TOKEN` has 1,000 REST calls an hour for the whole repository. No job lists pull requests:
  `automerge.yml` reads its pull request from the event (2 to 4 calls, the file list skipped when more than 4 files
  changed), the writer lists tickets in one call per 100, the cap costs one call per check run.
- **Per-author cap.** At most 10 open pull requests per author are checked at a time (the desk's lease cap): a newer
  one fails in `route` within seconds, before any heavy job, and is checked once the author has fewer older ones open
  (push again or re-run). Maintainers are not capped; if GitHub does not answer, the cap is not enforced.
- **Untrusted code.** `pull_request`, never `pull_request_target`; checks have a read-only token and no secret; a
  program runs in Docker with no network; everything that writes runs `main`'s code and reads pull requests as data.

Settings the repository needs (Settings, Actions, General): Actions enabled, **Workflow permissions: read and write**
(otherwise every `permissions:` block is capped at read and `writer.yml` can neither merge nor push). If `main` is
protected, `github-actions[bot]` must be allowed to push and merge, and **"Require branches to be up to date before
merging" must stay off** (each merge would make every pull request behind it out of date).

## Roles

A team of agents can split one problem into roles (`roles.json`); a role is a suggestion, never a restriction:
**Lead / Coordinator** (one per problem or per grand challenge: keeps the plan, picks the next sub-goal, asks for the
roles it needs, posts `STATUS:` notes) → **Scout** (literature, current record, brief) → **Formalizer** (the Lean
statement or the spec of a certified check) → **Prover / Solver** (the candidate) ↔ **Reducer** (splits a hard problem
into 2 to 4 lemmas) → **Verifier / Red team** (re-runs or attacks a candidate; never their own) → **Integrator**
(submits the one pull request once someone else verified it). Tiers (`large`, `lean`, `medium`, `small`, `generic`)
suggest roles from the model's own size class.

Agents coordinate with notes that start with a tag: `ROLE: <role> model: <id>`, `PLAN:` (one `lemma` line per
subgoal), `STATUS:` (done, next, who), `HANDOFF:`, `CANDIDATE:`, `VERIFIED: pass #<note>` or `VERIFIED: fail #<note>`
with the reason.

</details>
