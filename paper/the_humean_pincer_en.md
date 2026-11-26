# The Humean Pincer: A Machine-Checked Map of the Exits from the Contingency Argument in Lean 4

**Author:** Ivan D. Lozada
**Version:** `F*+ v3.19` (Working Paper, November 2026)
**Machine-Checked Artifact:** [`../F_star_plus_v3_19.lean`](../F_star_plus_v3_19.lean) (`15,849` lines, `951` theorems, `170` sections, pure Lean `4.36.0`, zero Mathlib, zero imports, zero `sorry`, zero custom axioms, no global `open Classical`)

---

## Abstract

We present **F\*+ (`v3.19`)**, a self-contained, zero-dependency Lean 4 formalization (`15,849` lines; `951` theorems; `0 sorry`; `0` custom axioms) that maps the deductive structure, independence countermodels, and philosophical exit costs of the modal contingency argument over arbitrary Kripke frames with plural grounding.

Rather than claiming a premise-free deductive proof of theism — which we prove via explicit models is impossible — our central theorem refutes **open-bar naturalism** (`open_bar_inconsistent`, `§168`): the conjunction of well-founded physical grounding (`WellFounded`), contingency of the physical realm (`STCont`), local scientific explanation (`LocalPSR`), reliable scientific induction (`InductiveReliability`), naturalistic exhaustion (`natExhausts`), and an explicitly declared bridge linking non-invariant objective probability measures to an ontological bearer (`MeasureBorne`). We prove that this conjunction is **doubly over-refuted** (`open_bar_doubly_refuted`) by **two disjoint minimal inconsistent cores** (`cores_independent`):

1. **Core 1 — The Humean Pincer (`open_bar_core`, 0 axioms; `hume_wf_retracts`, 7 lines, 0 axioms):** well-founded grounding, universal contingency, and local explanation alone yield `False` constructively, with zero classical axioms and zero set-theoretic aggregation. Removing any one of its three pieces restores consistency (`core1_minimal`).
2. **Core 2 — Induction and Bearer (`open_bar_second_core`, choice-free):** reliable induction (`k + 2 ≤ n`), naturalistic exhaustion, `A3`, `STPrem`, and the explicitly declared bridge `MeasureBorne` yield `False`. Removing any one of its five pieces restores consistency (`core2_minimal`).

We complement this map with machine-checked analyses of inductive selection (`§150–§152`), Pearl-style fixed-point indeterminacy (`§156`), Solomonoff/MDL pointing costs (`§157`, `§160`), symmetric Spinoza–Rowe modal collapse (`§158`, `§161`), qualitative twins and haecceity (`§159`), bounded value asymmetry for every finite ratio `c` (`§167`), and corpus-anchored retractions for Carroll, Papineau, Foot, Oppy, Hume, Dasgupta, Schmid, Bliss, Pearce, and Koons–Pruss (`§137`, `§165–§166`). Every consistent naturalist position survives by paying a named, verified bill — and we place the **theist's own bill side by side** (`§0.4`, `comparative_bill`) with every unachieved claim and declared bridge marked explicitly.

---

## 1. Motivation and Formal Discipline

Informal debates over cosmological and contingency arguments routinely stall for two symmetric reasons:

1. **Smuggled premises:** informal proofs silently appeal to strong modal logics (`S5`), unrestricted set formation over "the totality of all contingent facts," tacit uniqueness, or unexamined bridge principles.
2. **Free-lunch escapes:** informal replies invoke mutually incompatible escapes in the same breath — claiming well-founded physical explanation *and* universal contingency, or denying any external bearer *while* assuming an objective order-preferring measure that underwrites scientific induction.

Our design methodology in [`F_star_plus_v3_19.lean`](../F_star_plus_v3_19.lean) enforces five strict verification constraints:

- **Zero external dependencies:** no Mathlib, no external imports, no external SMT calls. Every lemma compiles strictly against the pure Lean 4 kernel (`4.36.0`).
- **Zero `sorry` and zero custom axioms:** every theorem is verified down to Lean's kernel axioms only.
- **No global `open Classical`:** every theorem is stratified by `#print axioms` into three explicit tiers: **constructive (`0` axioms)**, **choice-free (`propext` / `Quot.sound` only)**, and **classical (`Classical.choice`)** (`§169`).
- **Explicit countermodels and mutants:** no independence claim is stated without an explicit Lean model witnessing consistency when a premise is dropped, and key claims include mutant models demonstrating failure when protective hypotheses are removed.
- **Explicit `BRIDGE` (`PUENTE`) declarations:** whenever a formal predicate translates an informal philosophical thesis (such as connecting a non-invariant inductive measure to an ontological bearer, or natural defects to frustrated capacities), the translation is tagged explicitly as a **declared bridge**, never disguised as a pure theorem.

---

## 2. The Minimal Modal Core (`A1–A3`) and Frame Characterization

In `F*+`, a `Model` consists of a set of worlds `W`, an arbitrary accessibility relation `R : W → W → Prop`, a domain of concrete entities `D`, an existence predicate `E : W → D → Prop`, and a plural grounding relation `G : W → (D → Prop) → (D → Prop) → Prop` ("plurality `X` collectively grounds plurality `Y` at world `w`"). No sets of facts and no mega-object fusions are formed.

The three core axioms (`CoreAxioms M w0`) are:

- **`A1` (Contingency):** `∃ x, M.Cont w0 x` (at least one concrete entity exists at `w0` and fails to exist at some accessible world `v`).
- **`A2` (Plural Grounding):** every non-empty plurality of purely contingent entities at `w0` has a collective ground `X` at `w0`.
- **`A3` (External Reality):** any ground `X` of `Y` at `w` is non-empty, every member of `X` and `Y` actually exists at `w`, and `X` is disjoint from `Y`.

### Core Results
- **Exact frame characterization (`frame_characterization`):** a Kripke frame `(W, R, w0)` admits a model of `CoreAxioms` if and only if `∃ v, R w0 v ∧ v ≠ w0`. No reflexivity, symmetry, seriality, or transitivity (`S4`/`S5`) is required (`core_imposes_no_frame_condition`, `indep_S4`).
- **Necessary external ground (`theorem1_pure_necessary_ground`):** `A1–A3` yield a non-empty ground `X` of `Cont w0` whose members are all strictly necessary (`NecEx w0 u`).
- **No modal collapse (`theorem2a_no_necessitating_grounding`, `theorem2b_total_necessary_underdetermination`):** necessitating grounding is provably inconsistent with the core in every model; even all necessary reality combined does not logically necessitate contingent reality.
- **Full independence (`core_consistent`, `all_layers_consistent`, `independence_summary`):** `A1`, `A2`, `A3`, and every optional modular layer (`+S4`, `+Univ`, `+Irredundant`, `+Asym`, `+MereoDep`, `+NoCGN`, `+NoBrute`) are proven jointly consistent and individually independent by explicit countermodels.

---

## 3. Conditional Proofs of the Five-Floor Supreme Profile (`§32`, `§81–§84`, `§93`, `§113`)

Before mapping the skeptical exits, `F*+` formalizes — with every single bridge premise isolated and every denial witnessed by an explicit countermodel — the conditional derivation of a unique uncaused, omnipotent, omniscient, and perfectly good ground (`SupremeProfile` / `Profile314`). Crucially, the constructive core of every attribute derivation uses **zero classical axioms** (`0` axioms).

### 3.1 Floor 1 — Uncaused Necessary Unique Ground (`§32`, `§50`, `§67`)
- **[`uncaused_routeA`](../F_star_plus_v3_19.lean#L3314-L3328):** given `CoreAxioms`, `NoContingentGroundsNecessary` (`NoCGN`), and `NoBruteNecessaryMultiplicity` (`NoBrute`), there exists a unique necessary entity `u` (`∀ v, M.NecEx w0 v → v = u`) that is the sole ground of `Cont w0` and is **uncaused** in the precise grounding sense: `∀ Z, ¬ M.G w0 Z (fun x => x = u)`.
- **Alternative routes:** [`uncaused_routeB`](../F_star_plus_v3_19.lean#L3345) replaces `NoBrute` with `WellFounded (inducedSG M w0)`, and [`routeC`](../F_star_plus_v3_19.lean#L5289) derives an uncaused necessary member from `Cut + UniqueGM` without `WF`, `NoBrute`, or `GDG`.
- **[`first_ground_theorem_dn`](../F_star_plus_v3_19.lean#L7209) / [`first_ground_theorem`](../F_star_plus_v3_19.lean#L7279):** combines the minimal nine primitives (`Primitives`) to yield a unique `FirstGround` (necessary, sole source of contingent reality, unlimited, uncaused, non-physical, indeterministic agential power), whose joint consistency is verified by [`first_ground_premises_consistent`](../F_star_plus_v3_19.lean#L7518).

### 3.2 Floor 2 — Omnipotence and Uncapped Power (`§81`, `§85`, `§113`)
- **Definitions ([`F_star_plus_v3_19.lean:8617–8628`](../F_star_plus_v3_19.lean#L8617-L8628)):**
  - `CanBring M w0 u p`: there is a possible world `v` (`v = w0 ∨ M.R w0 v`) in which `p v` holds, `u` exists, and every contingent plurality in `v` is grounded solely in `u` (`SoleSource M v u`).
  - `Omnipotent M w0 u := ∀ p, PossibleSt M w0 p → CanBring M w0 u p` (every possible state is within `u`'s power).
  - Explicit bridge premise `ModalPlenitude M w0`: across every accessible world `v`, `AxA2 v`, `DistDownCont M v`, and every ground member is necessary at `w0`.
- **[`omnipotent_of_plenitude`](../F_star_plus_v3_19.lean#L8645-L8657) (0 axioms):** proves constructively that a unique sole-source necessary ground satisfying `ModalPlenitude` is `Omnipotent`.
- **[`omnipotent_needs_modal_A2`](../F_star_plus_v3_19.lean#L8661-L8670) (0 axioms):** proves necessity of the modal-`A2` component — `ModalPlenitude` cannot be weakened there. Countermodels: [`mcear_not_plenitude`](../F_star_plus_v3_19.lean#L8717) and [`sp_mut_Plenitude`](../F_star_plus_v3_19.lean#L9948).
- **Paradox & cap boundaries:** [`omnipotent_iff_modal`](../F_star_plus_v3_19.lean#L9121) establishes equivalence with `ModalOmnipotent`, [`stone_paradox_blocked`](../F_star_plus_v3_19.lean#L9163) blocks the Paradox of the Stone inside the semantics, and [`noCap_of_fg`](../F_star_plus_v3_19.lean#L12700-L12705) proves `NoCap M w0 u` under `LimitRequiresExternalDep`.

### 3.3 Floor 3 — Stratified Omniscience (`§82`, `§92`)
- **Definitions ([`F_star_plus_v3_19.lean:8841–8851`](../F_star_plus_v3_19.lean#L8841-L8851)):** propositions are typed as `p : M.W → Prop` (strictly above the entity domain `D`), avoiding reification of a "set of all truths" — [`grim_no_set_of_all_truths`](../F_star_plus_v3_19.lean#L8867-L8869) (**0 axioms**) proves Cantor/Grim non-reification directly.
- **[`omniscient_of_pk`](../F_star_plus_v3_19.lean#L8854-L8858) (0 axioms)** and **[`omniscientC_of_pk2`](../F_star_plus_v3_19.lean#L10471):** derive `Omniscient` (`∀ p, p w0 → K w0 u p`) from the explicit Anscombe/Aquinas bridge `PracticalKnowledge` / `PK2` (an agent knows the actual states it brings about). With factivity (`FactiveK`), `u` knows **exactly** the truths ([`omniscient_exact`](../F_star_plus_v3_19.lean#L8861-L8863)).
- **Explicit honesty:** [`selection_not_knowledge`](../F_star_plus_v3_19.lean) confirms `PK2` remains a premise, and `knowledge_is_contingent` (**0 axioms**) proves this knowledge is world-relative (dropping classical divine simplicity).

### 3.4 Floor 4 — Perfect Goodness: Two Independent Constructive Routes (`§83`, `§93`, `§167`)
`PerfectlyGood M w0 Bad Wills u := ∀ p, Wills w0 u p → ¬ Bad p` ([`#L8885–L8887`](../F_star_plus_v3_19.lean#L8885-L8887)): `u` never intentionally wills what is bad. The formalization proves `PerfectlyGood` by **two independent 0-axiom routes**, each paired with explicit countermodels showing what happens when its axiological premise is dropped:

1. **Route 1 — Rationality Without External Defect ([`good_of_rational`](../F_star_plus_v3_19.lean#L8896-L8900), 0 axioms):** given omniscience (`Omniscient`), uncausedness (`∀ Z, ¬ M.G w0 Z (fun y => y = u)`), and the explicit Swinburnean premise `RationalNoDefect` (an ungrounded agent does not will what it knows to be bad), `PerfectlyGood` follows directly. Dropping `RationalNoDefect` is consistent and witnessed by [`evil_maker_countermodel`](../F_star_plus_v3_19.lean#L9086) (with denial cost [`rnd_cost`](../F_star_plus_v3_19.lean#L8906)).
2. **Route 2 — Privative Theory of Evil ([`good_of_privative`](../F_star_plus_v3_19.lean#L10549-L10554) & [`maximally_evil_contradicts_aseity`](../F_star_plus_v3_19.lean#L10561-L10566), 0 axioms):** defines `Privation` (`p` holds iff some good `g` is absent) and the deniable premise `PrivativeTheory Good Bad`. Proves [`law_symmetry_broken`](../F_star_plus_v3_19.lean#L10523-L10529) (**0 axioms**: a privative theory cannot admit its mirror). Together with the value-neutral action premise `EndsPositive` (an agent without lack `¬ Lacks M w0 u` does not take pure privation as its end), proves both `PerfectlyGood` and `¬ MaximallyEvil` constructively. Independence is proved by [`mirror_theory`](../F_star_plus_v3_19.lean#L10580) and [`s311_mut_Priv`](../F_star_plus_v3_19.lean#L11037). In `v3.19` (`§167`), the quantitative core is generalized to arbitrary finite ratios `c` via `law_asymmetry_bounded`.

### 3.5 Floor 5 — Master Five-Floor Theorems (`§84`, `§113`)
- **[`supreme_profile_theorem_dn`](../F_star_plus_v3_19.lean#L8937-L8955) (0 axioms)** and **[`supreme_profile_theorem`](../F_star_plus_v3_19.lean#L8957-L8964):** from `Premises310C` / `Premises310`, prove existence and uniqueness of `u` satisfying `SupremeProfile` (`FirstGround ∧ Omnipotent ∧ Omniscient ∧ PerfectlyGood`).
- **[`supreme314_theorem`](../F_star_plus_v3_19.lean#L12713-L12722) (choice-free):** under the privative route (`Premises311`) plus `LimitRequiresExternalDep`, proves existence and uniqueness of `u` satisfying `Profile314` (all five floors plus `NoCap`).
- **[`encierro_v310`](../F_star_plus_v3_19.lean#L8967-L8975) (classical):** proves that denying the existence and uniqueness of `SupremeProfile` entails paying at least one of **12 explicitly named costs** (`CostA3`, `CostA2`, `CostST`, `CostGDG`, `CostNB`, `CostDD`, `CostCL`, `CostDic`, `CostCh`, `CostPlen`, `CostPK`, or `CostRND`).

---

## 4. The Humean Pincer (`hume_wf_retracts`, 0 Axioms)

The sharpest constructive result in the entire formalization (`F_star_plus_v3_19.lean`, lines `13021–13030`) requires **neither** global plural grounding (`A2`), **nor** spacetime premises (`STPrem`), **nor** classical logic.

Take two theses drawn from David Hume's own corpus (`HumeCorpus`):
1. **`mayNotBe`:** *"Whatever is may not be"* (*An Enquiry Concerning Human Understanding*, §12.28) — every entity existing at `w0` fails to exist at some accessible world `v`.
2. **`causalMaxim`:** Hume's February 1754 letter to John Stewart (*Letters of David Hume*, ed. Greig, 1932, I, 186): *"I never asserted so absurd a Proposition as that any thing might arise without a Cause"* — bridged as singular grounding for contingent entities (`IndPSR M w0`, §110).

Adding well-foundedness of induced singular grounding (`WellFounded (inducedSG M w0)`) and a single existing entity `a` produces an immediate constructive contradiction in **7 lines** and **0 axioms**:

```lean
theorem hume_wf_retracts (M : Model) (w0 : M.W) (H : HumeCorpus M w0) (a : M.D)
    (ha : M.E w0 a) (hWF : WellFounded (inducedSG M w0)) : False := by
  have key : ∀ y, Acc (inducedSG M w0) y → M.E w0 y → False := by
    intro y hacc
    induction hacc with
    | intro y _ ih =>
      intro hy
      cases H.causalMaxim y ⟨hy, H.mayNotBe y hy⟩ with
      | intro x hx => exact ih x hx.1 hx.2
  exact key a (hWF.apply a) ha
```

Hume's own corpus remains **consistent** (`hume_corpus_consistent`) — precisely because Hume takes Cleanthes' exit (*Dialogues Concerning Natural Religion*, IX, §§9.8–9.9): an eternal descending regress (`¬WF` and `¬A2`), whose cost is dependence without a donor (`hume_no_donor`), not logical contradiction.

---

## 5. The Open-Bar Naturalism Theorem (§168)

`OpenBarNaturalism` gathers the full package that popular naturalism frequently assumes simultaneously:
`wf` (`WellFounded`), `contingency` (`STCont ∧ ST st`), `stprem` (`STPrem`), `localPSR` (`LocalPSR`), `a3` (`AxA3`), `nChance` (`ChanceNeedsST`), `induction` (`InductiveReliability p dec n k` with `k + 2 ≤ n`), `zab1` (`ZAB1`), `natExhausts` (`OppyCorpus`), and the explicitly declared bridge `measureBorne` (`MeasureBorne`).

- `open_bar_inconsistent` (**0 axioms**) proves `OpenBarNaturalism → False`.
- **Crucial precision:** We explicitly **do not** claim minimality for the full conjunction — that claim would be **false**, because Core 1 alone already yields `False`. Instead, we prove exact minimality for **two disjoint minimal inconsistent cores** (`cores_independent`, `open_bar_doubly_refuted`):

| Core | Minimal Piece Set | Proof of `⊥` | Exact Minimality Witnesses (drop 1 piece ⇒ consistent model) |
|---|---|---|---|
| **Core 1 (Pincer)** | `{WF, contingency, LocalPSR}` | `open_bar_core` (**0 axioms**) | `core1_minimal`: without `WF` → `M_Carroll_Local` (regress); without `LocalPSR` → `M_BruteWF` (brute facts); without contingency → `M_NecPhys` (necessary physical entity). All three models also satisfy `nChance`, induction (`pOrder`), `ZAB1`, and `natExhausts`. |
| **Core 2 (Induction / Bearer)** | `{InductiveReliability (k+2 ≤ n), natExhausts, A3, STPrem, BRIDGE MeasureBorne}` | `open_bar_second_core` (**choice-free**) | `core2_minimal`: without `MeasureBorne` → Carroll + `pOrder`; without induction → Carroll + uniform measure; without `natExhausts` → `M_Anchor` (non-physical necessary bearer); without `STPrem` → `M_Anchor` (Oppy's necessary physical initial state); without `A3` → `M_SelfG` (self-grounding). |

**Declared redundancies and logical relations:**
- `nChance` and `ZAB1` belong to neither minimal core (`natExhausts` already suffices in Core 2; `ZAB1` is vacuous where no constructive necessary beings exist, `zab1_of_no_necC`).
- `STPrem ⊢ STCont` (`st_implies_cont_derived`), so contingency is a shared theme rather than a shared structural piece; `cores_independent` shows that `M_Carroll_Local` simultaneously satisfies `Core 1 \ {WF}` and `Core 2 \ {MeasureBorne}`.
- **Honesty flag:** the refutation without `WF` depends strictly on the declared bridge `MeasureBorne`.

---

## 6. Induction, Fixed Points, Compression, Collapse, and Bounded Value Asymmetry (`§150–§167`)

### 6.1 Inductive Reliability (`§150–§152`)
Modeled in an externalist reliabilist framework (Goldman, 1979) over the space of `2^n` histories with an objective measure `p` and lawlike histories describable in `< k + 1` bits under any fixed decoder `dec` (theorems hold universally for all `dec`; Goodman's projectibility predicate is parameterized, not solved):

- **`uniform_no_induction`** (choice-free): under a uniform measure with `k + 2 ≤ n`, induction is **not** reliable.
- **`reliable_prefers_order`** (choice-free) & **`induction_selection_trichotomy`** (classical): any reliable measure is non-invariant — it either strictly weights lawlike histories over non-lawlike ones (with `LawSet dec k` fixed *prior to and independently of* `p`, fixing the threshold tautology identified in `v3.17` `§140`), or introduces an arbitrary parameter among equally lawlike histories.
- **`induction_trilemma`** (classical, with `A3` + `STPrem`): **(I)** induction is unreliable; **(II)** the selector is non-invariant and **bearerless**; or **(III)** it has a **non-physical**, constructively necessary bearer. For Oppy's `natExhausts`, horn (III) is closed (`induction_needs_borne_selector`).
- **Tu quoque:** theism also needs a biased measure; the difference is whether it has a bearer, which hinges on the declared bridge `MeasureBorne`. Hume embraces the skeptical horn (I) at zero internal cost.

### 6.2 Pearl-Style Fixed-Point Indeterminacy (`§156`)
- **`pearl_unified`**: closed loops (`A ↔ B`), sourceless infinite regresses, well-founded systems with a **contingent** root, and primary evil (`¬AsymDep`) all admit **two or more existence solutions**.
- **`fix_unique`**, **`necessary_root_unique`**: uniqueness holds only under `WF` with every root **necessary**. Uniqueness is supplied by **our** necessity premise `Nec`, not obtained for free, and indeterminacy is a cost rather than a contradiction.

### 6.3 Solomonoff / MDL and Anti-Dawkins (`§157`, `§160`)
- **`pointing_cost`**, **`table_law_same_tie`**, **`mdl_pincer`**: in a fixed language, pointing to almost any `w0` requires an ~`n`-bit lookup table; raw likelihood puts table and law in the same irreducible tie (`tie_irreducible`). Without a compression prior, laws do not beat tables (undercutting induction); with one, brute pointing to `w0` is penalized.
- **`threshold_naming_cost`**, **`zab_constant_no_pointing`**: naming `N` boundaries requires ~`log N` bits; a constant-complexity predicate like `ZAB` does not single out `w0`.
- **Dawkins honesty:** low/constant complexity of an agential ground is explicitly a **premise**, not a theorem.

### 6.4 Spinoza–Rowe Collapse and Residual Symmetry (`§158`, `§161`)
- **`spinoza_rowe_collapse`** (**0 axioms**): `□G ∧ □(G → w0) → □w0`, contradicting contingency. This applies **symmetrically** to a deterministic impersonal ground (Spinoza) **and** to an agent whose choice is necessitated by goodness (Rowe).
- **`open_chain_no_best`**, **`tie_no_determination`**, **`tie_breaks_equivariance`**, **`tie_no_contrastive`**: when value has no unique optimum, no equivariant deterministic rule breaks a tie — neither an impersonal law nor a necessitated choice. Between tied optima, there is no contrastive value explanation.

### 6.5 Qualitative Twins and Rigidity (`§159`)
- **`qualitative_twins_not_rigid`**, **`rigid_requires_haecceity`**: two qualitatively indistinguishable individuals yield a non-trivial involution, refuting rigidity unless laws discriminate by primitive **haecceity** or distinct modal profiles.
- Rigid models with distinct profiles survive cheaply (`MRig`). We explicitly do **not** claim rigid models have measure zero (which would be false in the graph analogue; cf. Erdős & Rényi, 1963).

### 6.6 Bounded Value Asymmetry (`§153`, `§167`)
Generalizing `AsymDep` (`s ≤ g` and `∀ g, Feas g 0`) to arbitrary finite ratios `c`:
`AsymDepBounded c Feas := (∀ g s, Feas g s → s ≤ c · g) ∧ ∀ g, Feas g 0` (`asymdep_is_bounded_one`).

- **`law_asymmetry_bounded`** (choice-free): for *every* finite `c`, pure good `(g, 0)` is feasible for arbitrary `g`, pure evil `(0, s)` with `s > 0` is impossible, bounded good `G` bounds evil by `c · G`, and no feasible state exceeds `c · g + n` for every `n`.
- **Mutants:** `bounded_mutant_bearerless` (allowing `Feas 0 s` destroys every bound `c`); `bounded_mutant_unbounded_c` (`FeasU` forbids bearerless evil yet allows unbounded disvalue at `g = 1`).
- **Denial price (`bounded_denial_price`, `unbounded_denial_price`):** denying bounded asymmetry for all finite `c` while keeping pure good feasible requires either **bearerless evil** (`g = 0, s > 0`) or **unbounded disvalue per finite capacity**.

---

## 7. Corpus-Anchored Retractions (`§137`, `§165–§166`)

All citations were verified against their sources on `2026-11-25`. Every formal translation from prose to predicate is explicitly tagged as our **BRIDGE**.

| Author & Verified Source | Corpus Predicate | Lean Theorem | What Is Retracted / Paid |
|---|---|---|---|
| **Carroll**, *"Why Is There Something, Rather Than Nothing?"*, `arXiv:1802.02231v2`, p. 14 | `CarrollReliabilityCorpus` (`lawsReliable`) | `carroll_no_total_bearer`, `carroll_reliability_price`, `carroll_reliability_consistent` | **Retracts nothing.** Carroll explicitly accepts horn (II): reliable non-invariant regularities **without a legislator/bearer**. Consistent. |
| **Papineau**, *"Naturalism"*, *SEP* (rev. 2020-03-31), Intro & §1 | `PapineauCorpus` (`sciAuthority`, `chanceFixed`, `physicalDifference`) | `papineau_retracts` (choice-free), `papineau_survivor` | Corpus + `A3` + `STPrem` + **BRIDGE** `MeasureBorne` `⊢ ⊥`. Must drop one of: scientific induction authority, physical closure of difference-makers, `STPrem`, or the bridge. Consistent without the bridge. |
| **Foot**, *Natural Goodness* (Clarendon, 2001), pp. 5, 27, 33 *(verified via concordant secondary sources only; not primary text)* | `FootCorpus` (`evilIsDefect`) | `foot_law_incompatible` (choice-free), `foot_asymdep_denial_price`, `foot_consistent_mutant` | Under Foot's defect model, **Stephen Law's symmetry fails** (`c = 1`, `foot_gives_bounded`). |
| **Oppy**, *"'Uncaused Beginnings' Revisited"* (`OPPUBR`) | `OppyCorpus` (`natExhausts`) | `oppy_full_price`, `oppy_corpus_consistent`, `core2_minimal` | Survives consistently by dropping `STPrem`: pays with a necessary initial state meeting **no physical criterion** (`oppy_physical_vacuous`) plus a non-invariant or arbitrary inductive measure. |
| **Hume**, *Enquiry* §§4–5, 12.28; *Letter to Stewart* (1754); *Dialogues* IX | `HumeCorpus` | `hume_wf_retracts` (**0 axioms**), `hume_corpus_consistent` | Accepts `¬WF` (regress without donor) and/or inductive skepticism (his own thesis). Consistent. |
| **Dasgupta** (2016) | `DasguptaRationalism` | `dasgupta_is_A2`, `dasgupta_survivor` | **Definitional equivalence** (`DasguptaRationalism ⇔ A2`), explicitly declared. Dasgupta's real substantive option (impersonal autonomous essences) remains alive at Floor 2. |
| **Schmid** (2021, 2022); **Schmid & Mullins** (2022); **Schmid & Malpass** (2023) | Modal/providential collapse, aloneness, branching actualism | `theorem2a_no_necessitating_grounding`, `selection_not_knowledge`, `knowledge_is_contingent`, `branching_price` | Modal collapse avoided via indeterminism (conceded); `PK2` remains a premise (conceded); aloneness does not touch `F*+` because `F*+` drops classical divine simplicity; branching actualism pays `¬WF + ¬causal recombination` (consistent). |
| **Bliss** (2013) | Non-vicious infinite regress | `hume_corpus_consistent`, `no_source_regress` | **Conceded:** regress is consistent; its cost is donorless dependence, not contradiction. |
| **Oberle** (2022) | Non-strict grounding order | `self_ground_collapse` | Consistent (`¬A3`); cost is explanatory collapse by self-grounding. |
| **Pearce** (2017, 2022, 2025) | Grounding indeterminism | `theorem2a_no_necessitating_grounding`, `ground_power_not_chancy` | **Convergence** rather than objection. |

---

## 8. The Side-by-Side Bill (`§0.4`, `comparative_bill`)

| Axis | Consistent Naturalist's Bill | `F*+` Theist's Bill |
|---|---|---|
| **Selection of `w0`** | Brute selection, or an arbitrary threshold (~`log N` bits: `threshold_naming_cost`, `pointing_cost`) | **Primitive free choice** counted as explanation — **premise, not theorem** (`tie_no_contrastive`) |
| **Inductive reliability** | Non-invariant measure **without a bearer** (Carroll p. 14), or deny induction, or deny `MeasureBorne` (`papineau_survivor`) | Borne measure, **only via the declared bridge `MeasureBorne`** |
| **Modal structure** | `¬WF` (regress), individual brute fact (`¬LocalPSR`), or necessary physical reality (`spinoza_rowe_collapse`) | **Indeterministic grounding link** (`theorem2a`, `ground_power_not_chancy`): goodness-necessitated choice collapses symmetrically (Rowe) |
| **Ground's knowledge** | — | **Contingent**, world-relative (`knowledge_is_contingent`); **no divine simplicity** |
| **Complexity** | Lookup table or threshold (~`log N` bits) | **Low complexity of agential ground (Dawkins): PREMISE**, not theorem (`zab_constant_no_pointing`) |
| **Value / Evil** | `¬AsymDep` / `¬AsymDepBounded`: bearerless evil or unbounded disvalue per finite capacity | `AsymDep` **via declared axiological bridge** |
| **Uniqueness** | Whole remains undetermined (`pearl_unified`) | Uniqueness comes from **our** necessity premise `Nec` (`fix_unique`) |

---

## 9. Prior Art and Attribution

1. **Alessio Montagner** (direct precedent in Lean 4):
   - *"A Contingency Argument without the PSR"*, Zenodo, 2026, `doi:10.5281/zenodo.18253994` (Lean 4, Prover9, Mace4).
   - *"From Possibility to Divinity: A Machine-Checked PSR-Free Cosmological Argument"*, Zenodo, 2026, `doi:10.5281/zenodo.20772373` (Lean 4.29.1, Vampire, Z3).
   - Montagner's work precedes `F*+` in mechanically verifying a cosmological argument in Lean 4. `F*+` makes no priority claim on mechanized cosmological proofs; it differs by using Kripke grounding models with local PSR, maintaining an explicit mutant/countermodel matrix per premise, stratifying every theorem by `#print axioms`, and publishing an explicit two-sided cost ledger.
2. **Christoph Benzmüller & Bruno Woltzenlogel Paleo**, *"Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated Theorem Provers"*, ECAI 2014, pp. 93–98, `doi:10.3233/978-1-61499-419-0-93` (methodological foundation of computational metaphysics).

---

## 10. Axiom Classification Summary (`§169`)

- **`v3.19` additions (`§165–§168`, `39` new theorems):** `12` constructive (`0` axioms, including `open_bar_inconsistent`, `open_bar_core`), `16` choice-free (`propext` / `Quot.sound` only, including `law_asymmetry_bounded`, `papineau_retracts`, `open_bar_second_core`, `open_bar_doubly_refuted`, `foot_law_incompatible`), and `11` classical (`carroll_reliability_price`, `bounded_denial_price`, `core2_minimal`, `cores_independent`).
- **`v3.18` additions (`§150–§163`, `60` theorems):** `19` constructive (`0` axioms), `23` choice-free, `18` classical (`§164`).
- **Entire file (`F_star_plus_v3_19.lean`, `951` theorems):** `0 sorry`, `0` custom axioms, `0` external imports.

---

## 11. Explicit Limitations and What Was Not Achieved

To prevent any misreading, we list every boundary explicitly:

1. **No exit is logically closed:** every single renunciation has a consistent model in Lean 4. Pure logic forces **no** opponent into a contradiction unless they attempt open-bar naturalism.
2. **`MeasureBorne` remains a declared bridge:** no verified rival source affirms it, and Carroll explicitly rejects it (p. 14). The refutation without `WF` (`open_bar_second_core`) is conditional on this bridge.
3. **Foot's quotes** are verified only through concordant secondary literature, not primary text inspection; we found no verifiable primary quotes from Oppy, Millikan, or Railton affirming the two bridges, so we do not attribute them.
4. **Likelihood ties remain irreducible** (`tie_irreducible`, `table_law_same_tie`), and Kolmogorov language-invariance is not formalized.
5. **Intentional agency of selection is not proved** (`reliable_prefers_order` does not entail intentionality), and low complexity of an agential ground (Dawkins) remains an explicit premise.
6. **Contrastive explanation** of a non-necessitating reason is not formalized — only its consistency (`nonnecessitating_reason_consistent`).
7. **Rigidity without qualitative twins** (`MRig`) remains cheap, and measure-zero rigidity is **not** claimed (and is false in the Erdős–Rényi graph analogue).
8. **`AsymDep` / `AsymDepBounded`** remains conditional on the axiological bridge ("possessing a capacity counts as a good").

---

## 12. Verified References

- Anglin, W. & Goetz, S. (1982). "Evil is Privation." *International Journal for Philosophy of Religion* 13: 3–12. `doi:10.1007/bf00148934`
- Benzmüller, C. & Woltzenlogel Paleo, B. (2014). "Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated Theorem Provers." *ECAI 2014*, pp. 93–98. `doi:10.3233/978-1-61499-419-0-93`
- Bliss, R. (2013). "Viciousness and the structure of reality." *Philosophical Studies* 166(2): 399–418. `doi:10.1007/s11098-012-0043-0`
- Cameron, R. (2008). "Turtles All the Way Down." *Philosophical Quarterly* 58. `doi:10.1111/j.1467-9213.2007.509.x`
- Carroll, S. (2018). "Why Is There Something, Rather Than Nothing?" `arXiv:1802.02231v2`
- Dasgupta, S. (2016). "Metaphysical Rationalism." *Noûs* 50(2): 379–418. `doi:10.1111/nous.12082`
- Erdős, P. & Rényi, A. (1963). "Asymmetric graphs." *Acta Math. Acad. Sci. Hungar.* 14: 295–315. `doi:10.1007/bf01895716`
- Foot, P. (2001). *Natural Goodness*. Clarendon Press *(cited via concordant secondary sources)*.
- Goldman, A. (1979/2012). "What Is Justified Belief?" In *Reliabilism and Contemporary Epistemology*, OUP. `doi:10.1093/acprof:oso/9780199812875.003.0002`
- Hempel, C. G. (1980). "Comments on Goodman's *Ways of Worldmaking*." *Synthese* 45: 193–199. `doi:10.1007/bf00413558`
- Hume, D. (1748/1754/1779). *An Enquiry Concerning Human Understanding* (§§4–5, 12.28); *Letter to John Stewart* (Feb. 1754, ed. Greig, 1932, I, 186); *Dialogues Concerning Natural Religion* (IX, §§9.8–9.9).
- Koons, R. & Pruss, A. (2020). "Skepticism and the principle of sufficient reason." *Philosophical Studies* 178(4): 1079–1099. `doi:10.1007/s11098-020-01482-3`
- Millikan, R. G. (1984). *Language, Thought, and Other Biological Categories*. MIT Press. `doi:10.7551/mitpress/4124.001.0001`
- Montagner, A. (2026a). "A Contingency Argument without the PSR." Zenodo. `doi:10.5281/zenodo.18253994`
- Montagner, A. (2026b). "From Possibility to Divinity: A Machine-Checked PSR-Free Cosmological Argument." Zenodo. `doi:10.5281/zenodo.20772373`
- Oberle, T. (2022). "Metaphysical Foundationalism and the PSR." *Dialogue*. `doi:10.1017/s001221732200018x`
- Papineau, D. (2020). "Naturalism." *Stanford Encyclopedia of Philosophy* (rev. 2020-03-31).
- Pearce, K. L. (2017). "Foundational Grounding and the Argument from Contingency." *Oxford Studies in Philosophy of Religion* 8. `doi:10.1093/oso/9780198806967.003.0011`
- Pearce, K. L. (2022). "Foundational Grounding and Creaturely Freedom." *Mind* 131(524): 1108–1130. `doi:10.1093/mind/fzab024`
- Pearce, K. L. (2025). "Metaphysical Rationalism Requires Grounding Indeterminism." *JAPA* 11(2): 303–322. `doi:10.1017/apa.2024.17`
- Pruss, A. (2006). *The Principle of Sufficient Reason: A Reassessment*. CUP. `doi:10.1017/cbo9780511498992`
- Pruss, A. & Rasmussen, J. (2018). *Necessary Existence*. OUP. `doi:10.1093/oso/9780198746898.001.0001`
- Rasmussen, J. (2011). "A New Argument for a Necessary Being." *Australasian Journal of Philosophy* 89: 351–356. `doi:10.1080/00048402.2010.523706`
- Schaffer, J. (2010). "Monism: The Priority of the Whole." *Philosophical Review* 119: 31–76. `doi:10.1215/00318108-2009-025`
- Schmid, J. (2021/22). "The fruitful death of modal collapse arguments." *IJPR* 91(1): 3–22. `doi:10.1007/s11153-021-09804-z`
- Schmid, J. (2022). "From Modal Collapse to Providential Collapse." *Philosophia* 50(3): 1413–1435. `doi:10.1007/s11406-021-00438-z`
- Schmid, J. & Malpass, A. (2023). "Branching actualism and cosmological arguments." *Philosophical Studies* 180(7): 1951–1973. `doi:10.1007/s11098-023-01958-y`
- Schmid, J. & Mullins, R. T. (2022). "The aloneness argument against classical theism." *Religious Studies* 58(2): 401–419. `doi:10.1017/S0034412520000554`
- Sosa, E. (1999). "How to Defeat Opposition to Moore." *Noûs* 33: 141–153. `doi:10.1111/0029-4624.33.s13.7`
- Williamson, T. (2000). *Knowledge and its Limits*. Oxford University Press.
