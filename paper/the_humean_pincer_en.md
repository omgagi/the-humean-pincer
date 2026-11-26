# The Humean Pincer: A Machine-Checked Map of the Exits from the Contingency Argument in Lean 4

**Author:** Ivan D. Lozada
**Code version:** `F*+ v3.19` · Working paper, November 2026 · Revised text
**Machine-Checked Artifact:** [`../F_star_plus_v3_19.lean`](../F_star_plus_v3_19.lean) (`15,849` lines, `951` theorems, `170` sections, pure Lean `4.36.0`, zero Mathlib, zero imports, zero `sorry`, zero custom axioms, no global `open Classical`)

---

## Abstract

We present **F\*+ (`v3.19`)**, a self-contained, zero-dependency Lean 4 formalization (`15,849` lines; `951` theorems; `0 sorry`; `0` custom axioms) that maps the deductive structure, independence countermodels, and philosophical exit costs of the modal contingency argument over arbitrary Kripke frames with plural grounding.

Two results answer different questions. On the positive side, `supreme311_theorem` proves that the premises collected in `Premises311` suffice for a unique being to satisfy the first-ground profile, including omnipotence, knowledge and goodness as defined in the model. On the critical side, `open_bar_inconsistent` proves that a specified package of naturalist commitments is inconsistent. We call that package *open-bar naturalism*. Two subsets of its hypotheses each suffice for a contradiction (`open_bar_doubly_refuted`). Minimality is relative to the listed pieces of each subset.

1. **Grounding and contingency.** `open_bar_core` constructively derives a contradiction from well-founded grounding, physical contingency with a physical witness, and the local explanation principle `LocalPSR`. For each of the three pieces an explicit model satisfies the other two (`core1_minimal`). Section 3 gives the related argument `hume_wf_retracts`, formulated for every existing entity.
2. **Induction and bearer.** `open_bar_second_core` derives a contradiction from inductive reliability in the model (`k + 2 ≤ n`), naturalistic exhaustion, `A3`, `STPrem` and `MeasureBorne`. The last premise requires a bearer for the non-invariant measure under discussion. For each of the five pieces a model satisfies the remaining pieces of this core (`core2_minimal`).

We complement this map with machine-checked analyses of inductive selection (`§150–§152`), Pearl-style fixed-point indeterminacy (`§156`), Solomonoff/MDL pointing costs (`§157`, `§160`), symmetric Spinoza–Rowe modal collapse (`§158`, `§161`), qualitative twins and haecceity (`§159`), bounded value asymmetry for every finite ratio `c` (`§167`), and corpus-anchored retractions for Carroll, Papineau, Foot, Oppy, Hume, Dasgupta, Schmid, Bliss, Pearce, and Koons–Pruss (`§137`, `§165–§166`). Section 7 compares the philosophical commitments of the theistic model with those of the naturalist countermodels.

---

## 1. Motivation and Formal Discipline

Informal debates over cosmological and contingency arguments routinely stall for two symmetric reasons:

1. **Smuggled premises:** informal proofs silently appeal to strong modal logics (`S5`), unrestricted set formation over "the totality of all contingent facts," tacit uniqueness, or unexamined bridge principles.
2. **Compatibility of assumptions.** An infinite regress, a brute fact and a necessary physical initial state are distinct responses to the argument. To test one response, the formalization specifies which premises it retains and constructs a model of them. To establish incompatibility, it identifies a set of premises sufficient for contradiction.

Our design methodology in [`F_star_plus_v3_19.lean`](../F_star_plus_v3_19.lean) enforces five strict verification constraints:

- **Zero external dependencies:** no Mathlib, no external imports, no external SMT calls. Every lemma compiles strictly against the pure Lean 4 kernel (`4.36.0`).
- **Zero `sorry` and zero custom axioms:** every theorem is verified down to Lean's kernel axioms only.
- **No global `open Classical`:** every theorem is stratified by `#print axioms` into three explicit tiers: **constructive (`0` axioms)**, **choice-free (`propext` / `Quot.sound` only)**, and **classical (`Classical.choice`)** (`§169`). An axiom count reports proof dependencies. Philosophical assumptions occur explicitly as hypotheses in theorem statements.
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

### From necessary grounding to the attributes of a first ground

Under what conditions does an uncaused, omnipotent and perfectly good being exist? Grounding here concerns what accounts for an entity’s existence. A ground can be prior in the order of explanation even if time has no first instant.

The core result above yields a nonempty ground of all contingent entities whose members are necessary. Further premises determine whether one being has all the attributes in question.

- **Uncaused.** Route A adds that contingent entities cannot ground what is necessary and rules out brute multiplicity among necessary beings. It yields a unique necessary being that grounds all contingent entities and is itself grounded by no plurality. [Theorem `uncaused_routeA`](../F_star_plus_v3_19.lean#L3312-L3321)
- **Omnipotent.** In the model, a being can bring about a state if that state obtains at an actual or accessible world where the being exists and is the sole source of contingent reality. One sufficient route assumes that the being is already the sole source at the actual world, exists at every accessible world and meets the theorem’s uniqueness condition, together with `A3` and modal plenitude. Its power then extends to every possible state in this sense. [Definitions and proof](../F_star_plus_v3_19.lean#L8612-L8658)
- **Perfectly good.** The predicate means that the being never wills anything bad. One route assumes omniscience, absence of any ground of the being itself, and the principle that such an agent does not will what it knows to be bad. Another treats evil as the privation of a good and assumes that an agent lacking nothing does not adopt a pure privation as an end. [Rationality route](../F_star_plus_v3_19.lean#L8883-L8900) · [Privation route](../F_star_plus_v3_19.lean#L10534-L10554)

Separate witnesses for the attributes would leave open whether one being has them all. Under the ten hypotheses of `Premises311`, `supreme311_theorem` establishes that **one and the same being** satisfies the full profile and that this being is unique. The joint proof uses the privation route to goodness. Its premises include substantive commitments about agency, practical knowledge, value and ends. [Premises, profile and joint proof](../F_star_plus_v3_19.lean#L10622-L10676)

---

## 3. The Humean Pincer (`hume_wf_retracts`, 0 Axioms)

The Humean argument in [`hume_wf_retracts`](../F_star_plus_v3_19.lean#L13021-L13030) uses a singular grounding relation. Its hypotheses include the existence of an entity and well-foundedness of this relation. Neither plural grounding (`A2`) nor a spacetime premise (`STPrem`) enters the proof.

Our reconstruction [`HumeCorpus`](../F_star_plus_v3_19.lean#L13001-L13017) makes two interpretive choices.
1. **`mayNotBe`.** Hume argues that the nonexistence of what exists is conceivable (*An Enquiry Concerning Human Understanding*, §12.28). We represent this as the existence, for each actual entity, of an accessible world in which that entity does not exist.
2. **`causalMaxim`.** Hume’s February 1754 letter to John Stewart discusses whether anything might *arise* without a cause (*Letters of David Hume*, ed. Greig, I, 186). We use `IndPSR` to give every contingent entity an existing singular ground. This interpretation extends the requirement to contingent entities that never began to exist and treats the relevant relation as explanatory grounding.

With the two added hypotheses, the result follows by well-founded induction. Every existing entity is contingent by `mayNotBe` and so has an existing predecessor by `causalMaxim`. The same reasoning applies to that predecessor. Well-founded induction thus rules out the existence of the entity we started with. Lean reports zero axiom dependencies for the proof.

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

`hume_corpus_consistent` exhibits a model satisfying both interpretive hypotheses when grounding admits a regress with no first ground (`¬WF`). This illustrates the option Cleanthes describes in the *Dialogues Concerning Natural Religion* (IX, §§9.8–9.9). The consistency of the reconstruction and its historical attribution are separate questions.

---

## 4. The Open-Bar Naturalism Theorem (§168)

`OpenBarNaturalism` names the following package in the formalization.
`wf` (`WellFounded`), `contingency` (`STCont ∧ ST st`), `stprem` (`STPrem`), `localPSR` (`LocalPSR`), `a3` (`AxA3`), `nChance` (`ChanceNeedsST`), `induction` (`InductiveReliability p dec n k` with `k + 2 ≤ n`), `zab1` (`ZAB1`), `natExhausts` (`OppyCorpus`), and the explicitly declared bridge `measureBorne` (`MeasureBorne`).

- `open_bar_inconsistent` (**0 axioms**) proves `OpenBarNaturalism → False`.
- `core1_minimal` and `core2_minimal` establish minimality separately for the two sets of pieces listed below. Dropping a premise from one core can leave the other contradiction intact.

| Core | Minimal Piece Set | Proof of `⊥` | Exact Minimality Witnesses (drop 1 piece ⇒ consistent model) |
|---|---|---|---|
| **Core 1 (Pincer)** | `{WF, contingency, LocalPSR}` | `open_bar_core` (**0 axioms**) | `core1_minimal`: without `WF` → `M_Carroll_Local` (regress); without `LocalPSR` → `M_BruteWF` (brute facts); without contingency → `M_NecPhys` (necessary physical entity). All three models also satisfy `nChance`, induction (`pOrder`), `ZAB1`, and `natExhausts`. |
| **Core 2 (Induction / Bearer)** | `{InductiveReliability (k+2 ≤ n), natExhausts, A3, STPrem, BRIDGE MeasureBorne}` | `open_bar_second_core` (**choice-free**) | `core2_minimal`: without `MeasureBorne` → Carroll + `pOrder`; without induction → Carroll + uniform measure; without `natExhausts` → `M_Anchor` (non-physical necessary bearer); without `STPrem` → `M_Anchor` (Oppy's necessary physical initial state); without `A3` → `M_SelfG` (self-grounding). |

**Declared redundancies and logical relations:**
- `nChance` and `ZAB1` belong to neither minimal core (`natExhausts` already suffices in Core 2; `ZAB1` is vacuous where no constructive necessary beings exist, `zab1_of_no_necC`).
- `STPrem ⊢ STCont` (`st_implies_cont_derived`), so contingency is a shared theme rather than a shared structural piece; `cores_independent` shows that `M_Carroll_Local` simultaneously satisfies `Core 1 \ {WF}` and `Core 2 \ {MeasureBorne}`.
- **Honesty flag:** the refutation without `WF` depends strictly on the declared bridge `MeasureBorne`.

---

## 5. Induction, Fixed Points, Compression, Collapse, and Bounded Value Asymmetry (`§150–§167`)

### 5.1 Inductive Reliability (`§150–§152`)
Modeled in an externalist reliabilist framework (Goldman, 1979) over the space of `2^n` histories with an objective measure `p` and lawlike histories describable in `< k + 1` bits under any fixed decoder `dec` (theorems hold universally for all `dec`; Goodman's projectibility predicate is parameterized, not solved):

- **`uniform_no_induction`** (choice-free): under a uniform measure with `k + 2 ≤ n`, induction is **not** reliable.
- **`reliable_prefers_order`** (choice-free) & **`induction_selection_trichotomy`** (classical): any reliable measure is non-invariant — it either strictly weights lawlike histories over non-lawlike ones (with `LawSet dec k` fixed *prior to and independently of* `p`, fixing the threshold tautology identified in `v3.17` `§140`), or introduces an arbitrary parameter among equally lawlike histories.
- **`induction_trilemma`** (classical, with `A3` + `STPrem`): **(I)** induction is unreliable; **(II)** the selector is non-invariant and **bearerless**; or **(III)** it has a **non-physical**, constructively necessary bearer. For Oppy's `natExhausts`, horn (III) is closed (`induction_needs_borne_selector`).
- **Tu quoque:** theism also needs a biased measure; the difference is whether it has a bearer, which hinges on the declared bridge `MeasureBorne`. Hume embraces the skeptical horn (I) at zero internal cost.

### 5.2 Pearl-Style Fixed-Point Indeterminacy (`§156`)
- **`pearl_unified`**: closed loops (`A ↔ B`), sourceless infinite regresses, well-founded systems with a **contingent** root, and primary evil (`¬AsymDep`) all admit **two or more existence solutions**.
- **`fix_unique`**, **`necessary_root_unique`** give sufficient conditions for uniqueness of the existence solution under well-foundedness and necessary roots. The examples above exhibit indeterminacy when those conditions are relaxed.

### 5.3 Solomonoff / MDL and Anti-Dawkins (`§157`, `§160`)
- **`pointing_cost`**, **`table_law_same_tie`**, **`mdl_pincer`**: in a fixed language, pointing to almost any `w0` requires an ~`n`-bit lookup table; raw likelihood puts table and law in the same irreducible tie (`tie_irreducible`). Without a compression prior, laws do not beat tables (undercutting induction); with one, brute pointing to `w0` is penalized.
- **`threshold_naming_cost`**, **`zab_constant_no_pointing`**: naming `N` boundaries requires ~`log N` bits; a constant-complexity predicate like `ZAB` does not single out `w0`.
- **Dawkins honesty:** low/constant complexity of an agential ground is explicitly a **premise**, not a theorem.

### 5.4 Spinoza–Rowe Collapse and Residual Symmetry (`§158`, `§161`)
- **`spinoza_rowe_collapse`** (**0 axioms**): `□G ∧ □(G → w0) → □w0`, contradicting contingency. This applies **symmetrically** to a deterministic impersonal ground (Spinoza) **and** to an agent whose choice is necessitated by goodness (Rowe).
- **`open_chain_no_best`**, **`tie_no_determination`**, **`tie_breaks_equivariance`**, **`tie_no_contrastive`**: when value has no unique optimum, no equivariant deterministic rule breaks a tie — neither an impersonal law nor a necessitated choice. Between tied optima, there is no contrastive value explanation.

### 5.5 Qualitative Twins and Rigidity (`§159`)
- **`qualitative_twins_not_rigid`**, **`rigid_requires_haecceity`**: two qualitatively indistinguishable individuals yield a non-trivial involution, refuting rigidity unless laws discriminate by primitive **haecceity** or distinct modal profiles.
- Rigid models with distinct profiles survive cheaply (`MRig`). We explicitly do **not** claim rigid models have measure zero (which would be false in the graph analogue; cf. Erdős & Rényi, 1963).

### 5.6 Bounded Value Asymmetry (`§153`, `§167`)
Generalizing `AsymDep` (`s ≤ g` and `∀ g, Feas g 0`) to arbitrary finite ratios `c`:
`AsymDepBounded c Feas := (∀ g s, Feas g s → s ≤ c · g) ∧ ∀ g, Feas g 0` (`asymdep_is_bounded_one`).

- **`law_asymmetry_bounded`** (choice-free): for *every* finite `c`, pure good `(g, 0)` is feasible for arbitrary `g`, pure evil `(0, s)` with `s > 0` is impossible, bounded good `G` bounds evil by `c · G`, and no feasible state exceeds `c · g + n` for every `n`.
- **Mutants:** `bounded_mutant_bearerless` (allowing `Feas 0 s` destroys every bound `c`); `bounded_mutant_unbounded_c` (`FeasU` forbids bearerless evil yet allows unbounded disvalue at `g = 1`).
- **Denial price (`bounded_denial_price`, `unbounded_denial_price`):** denying bounded asymmetry for all finite `c` while keeping pure good feasible requires either **bearerless evil** (`g = 0, s > 0`) or **unbounded disvalue per finite capacity**.

---

## 6. Corpus-Anchored Retractions (`§137`, `§165–§166`)

The source review reported in this version was conducted on 25 November 2026. The table identifies the source used for each reconstruction, including the use of secondary literature for Foot. A predicate that translates a philosophical claim into the model is marked as an interpretive bridge.

| Author & Verified Source | Corpus Predicate | Lean Theorem | What Is Retracted / Paid |
|---|---|---|---|
| **Carroll**, *"Why Is There Something, Rather Than Nothing?"*, `arXiv:1802.02231v2`, p. 14 | `CarrollReliabilityCorpus` (`lawsReliable`) | `carroll_no_total_bearer`, `carroll_reliability_price`, `carroll_reliability_consistent` | **Retracts nothing.** Carroll explicitly accepts horn (II): reliable non-invariant regularities **without a legislator/bearer**. Consistent. |
| **Papineau**, *"Naturalism"*, *SEP* (rev. 2020-03-31), Intro & §1 | `PapineauCorpus` (`sciAuthority`, `chanceFixed`, `physicalDifference`) | `papineau_retracts` (choice-free), `papineau_survivor` | Corpus + `A3` + `STPrem` + **BRIDGE** `MeasureBorne` `⊢ ⊥`. Must drop one of: scientific induction authority, physical closure of difference-makers, `STPrem`, or the bridge. Consistent without the bridge. |
| **Foot**, *Natural Goodness* (Clarendon, 2001), pp. 5, 27, 33 *(verified via concordant secondary sources only; not primary text)* | `FootCorpus` (`evilIsDefect`) | `foot_law_incompatible` (choice-free), `foot_asymdep_denial_price`, `foot_consistent_mutant` | Under Foot's defect model, **Stephen Law's symmetry fails** (`c = 1`, `foot_gives_bounded`). |
| **Oppy**, *"'Uncaused Beginnings' Revisited"* (`OPPUBR`) | `OppyCorpus` (`natExhausts`) | `oppy_full_price`, `oppy_corpus_consistent`, `core2_minimal` | Survives consistently by dropping `STPrem`: pays with a necessary initial state meeting **no physical criterion** (`oppy_physical_vacuous`) plus a non-invariant or arbitrary inductive measure. |
| **Hume**, *Enquiry* §§4–5, 12.28; *Letter to Stewart* (1754); *Dialogues* IX | `HumeCorpus` | `hume_wf_retracts` (**0 axioms**), `hume_corpus_consistent` | The reconstruction admits a consistent model with `¬WF` (regress without a first ground). |
| **Dasgupta** (2016) | `DasguptaRationalism` | `dasgupta_is_A2`, `dasgupta_survivor` | **Definitional equivalence** (`DasguptaRationalism ⇔ A2`), explicitly declared. Dasgupta's real substantive option (impersonal autonomous essences) remains alive at Floor 2. |
| **Schmid** (2021, 2022); **Schmid & Mullins** (2022); **Schmid & Malpass** (2023) | Modal/providential collapse, aloneness, branching actualism | `theorem2a_no_necessitating_grounding`, `selection_not_knowledge`, `knowledge_is_contingent`, `branching_price` | Modal collapse avoided via indeterminism (conceded); `PK2` remains a premise (conceded); aloneness does not touch `F*+` because `F*+` drops classical divine simplicity; branching actualism pays `¬WF + ¬causal recombination` (consistent). |
| **Bliss** (2013) | Non-vicious infinite regress | `hume_corpus_consistent`, `no_source_regress` | **Conceded:** regress is consistent; its cost is donorless dependence, not contradiction. |
| **Oberle** (2022) | Non-strict grounding order | `self_ground_collapse` | Consistent (`¬A3`); cost is explanatory collapse by self-grounding. |
| **Pearce** (2017, 2022, 2025) | Grounding indeterminism | `theorem2a_no_necessitating_grounding`, `ground_power_not_chancy` | **Convergence** rather than objection. |

---

## 7. The Side-by-Side Bill (`§0.4`, `comparative_bill`)

| Axis | Consistent Naturalist's Bill | `F*+` Theist's Bill |
|---|---|---|
| **Selection of `w0`** | Brute selection, or an arbitrary threshold (~`log N` bits: `threshold_naming_cost`, `pointing_cost`) | **Primitive free choice** counted as explanation — **premise, not theorem** (`tie_no_contrastive`) |
| **Inductive reliability** | Non-invariant measure **without a bearer** (Carroll p. 14), or deny induction, or deny `MeasureBorne` (`papineau_survivor`) | Borne measure, **only via the declared bridge `MeasureBorne`** |
| **Modal structure** | `¬WF` (regress), individual brute fact (`¬LocalPSR`), or necessary physical reality (`spinoza_rowe_collapse`) | **Indeterministic grounding link** (`theorem2a`, `ground_power_not_chancy`): goodness-necessitated choice collapses symmetrically (Rowe) |
| **Ground's knowledge** | — | **Contingent**, world-relative (`knowledge_is_contingent`); **no divine simplicity** |
| **Complexity** | Lookup table or threshold (~`log N` bits) | **Low complexity of agential ground (Dawkins): PREMISE**, not theorem (`zab_constant_no_pointing`) |
| **Value / Evil** | `¬AsymDep` / `¬AsymDepBounded`: bearerless evil or unbounded disvalue per finite capacity | `AsymDep` **via declared axiological bridge** |
| **Uniqueness of the existence solution** | The examples in `pearl_unified` admit multiple solutions | `fix_unique` uses well-foundedness and necessary roots. Uniqueness of the being satisfying `Profile311` is a separate result. |

---

## 8. Prior Art and Attribution

1. **Alessio Montagner** (direct precedent in Lean 4):
   - *"A Contingency Argument without the PSR"*, Zenodo, 2026, `doi:10.5281/zenodo.18253994` (Lean 4, Prover9, Mace4).
   - *"From Possibility to Divinity: A Machine-Checked PSR-Free Cosmological Argument"*, Zenodo, 2026, `doi:10.5281/zenodo.20772373` (Lean 4.29.1, Vampire, Z3).
   - Montagner's work precedes `F*+` in mechanically verifying a cosmological argument in Lean 4. `F*+` makes no priority claim on mechanized cosmological proofs; it differs by using Kripke grounding models with local PSR, maintaining an explicit mutant/countermodel matrix per premise, stratifying every theorem by `#print axioms`, and publishing an explicit two-sided cost ledger.
2. **Christoph Benzmüller & Bruno Woltzenlogel Paleo**, *"Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated Theorem Provers"*, ECAI 2014, pp. 93–98, `doi:10.3233/978-1-61499-419-0-93` (methodological foundation of computational metaphysics).

---

## 9. Axiom Classification Summary (`§169`)

- **`v3.19` additions (`§165–§168`, `39` new theorems):** `12` constructive (`0` axioms, including `open_bar_inconsistent`, `open_bar_core`), `16` choice-free (`propext` / `Quot.sound` only, including `law_asymmetry_bounded`, `papineau_retracts`, `open_bar_second_core`, `open_bar_doubly_refuted`, `foot_law_incompatible`), and `11` classical (`carroll_reliability_price`, `bounded_denial_price`, `core2_minimal`, `cores_independent`).
- **`v3.18` additions (`§150–§163`, `60` theorems):** `19` constructive (`0` axioms), `23` choice-free, `18` classical (`§164`).
- **Entire file (`F_star_plus_v3_19.lean`, `951` theorems):** `0 sorry`, `0` custom axioms, `0` external imports.

---

## 10. Explicit Limitations and What Was Not Achieved

To prevent any misreading, we list every boundary explicitly:

1. **Scope of the countermodels.** For each piece of each minimal core, the code supplies a model satisfying the other pieces of that core. A contradiction follows whenever the hypotheses of either core are all retained. These results concern the packages formalized here.
2. **`MeasureBorne` remains a declared bridge:** no verified rival source affirms it, and Carroll explicitly rejects it (p. 14). The refutation without `WF` (`open_bar_second_core`) is conditional on this bridge.
3. **Foot's quotes** are verified only through concordant secondary literature, not primary text inspection; we found no verifiable primary quotes from Oppy, Millikan, or Railton affirming the two bridges, so we do not attribute them.
4. **Likelihood ties remain irreducible** (`tie_irreducible`, `table_law_same_tie`), and Kolmogorov language-invariance is not formalized.
5. **Agency.** `reliable_prefers_order` establishes a preference in the measure over histories. Inferring an intentional selector requires a further premise. The positive argument for the first ground declares its own agency assumptions, and low agential complexity in the comparison with Dawkins also remains a premise.
6. **Contrastive explanation** of a non-necessitating reason is not formalized — only its consistency (`nonnecessitating_reason_consistent`).
7. **Rigidity without qualitative twins** (`MRig`) remains cheap, and measure-zero rigidity is **not** claimed (and is false in the Erdős–Rényi graph analogue).
8. **`AsymDep` / `AsymDepBounded`** remains conditional on the axiological bridge ("possessing a capacity counts as a good").

---

## 11. Verified References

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
