# The Humean Pincer: A Machine-Checked Map of the Exits from the Contingency Argument in Lean 4

**Author:** Ivan D. Lozada
**Formalization:** [`F_star_plus_v3_19.lean`](F_star_plus_v3_19.lean) — `15,849` lines · `951` theorems · `170` sections · **Pure Lean 4 (`4.36.0`)** · `0` imports · `0` Mathlib · `0 sorry` · `0` custom axioms · no global `open Classical`
**Working Papers:** [English (`paper/the_humean_pincer_en.md`)](paper/the_humean_pincer_en.md) · [Español (`paper/la_tenaza_humeana_es.md`)](paper/la_tenaza_humeana_es.md) · [Original v3.19 Summary (`paper/ABSTRACT_v3_19.md`)](paper/ABSTRACT_v3_19.md)

---

## What This Repository Proves — and What It Does Not

Pure logic does **not** prove the existence of God from zero premises. Every exit from the contingency argument has an explicit, consistent model inside [`F_star_plus_v3_19.lean`](F_star_plus_v3_19.lean).

What *is* machine-checked as a theorem is the refutation of **open-bar naturalism** — the popular package that wants all of the following at once:
1. well-founded physical grounding (`WellFounded`),
2. contingency of the physical universe (`STCont`),
3. local scientific explanation (`LocalPSR`),
4. reliable scientific induction (`InductiveReliability`),
5. naturalistic exhaustion (`natExhausts`), and
6. the explicitly declared bridge that a non-invariant objective measure requires a bearer (`MeasureBorne`).

Every consistent naturalism pays a **named, formally verified bill** — and the theism of `F*+` pays its own bill too, shown side by side below.

---

## 1. The Humean Pincer (7 Lines, 0 Axioms)

At lines `13021–13030` of [`F_star_plus_v3_19.lean`](F_star_plus_v3_19.lean#L13021-L13030), `hume_wf_retracts` proves constructively — with **zero** axioms (not even `propext`, `Quot.sound`, or `Classical.choice`) — that David Hume's own *"Whatever is may not be"* (*Enquiry* 12.28) together with his 1754 causal maxim (*"I never asserted so absurd a Proposition as that any thing might arise without a Cause"*), well-foundedness (`WellFounded`), and at least one existing entity derive `False` without needing spacetime premises, global PSR, or set aggregation:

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

---

## 2. Conditional Proofs of the Five-Floor Supreme Profile (`§32`, `§81–§84`, `§93`, `§113`)

In addition to mapping the skeptical exits, [`F_star_plus_v3_19.lean`](F_star_plus_v3_19.lean) proves conditional existence and uniqueness of a **five-floor supreme profile** (`SupremeProfile`, `Profile314`), making every single premise, bridge, and countermodel explicit:

| Attribute | Lean 4 Theorems & Definitions | Explicit Premise / Bridge | Axiom Tier & Countermodels |
|---|---|---|---|
| **Uncaused** | [`uncaused_routeA`](F_star_plus_v3_19.lean#L3314-L3328), [`uncaused_routeB`](F_star_plus_v3_19.lean#L3345), [`routeC`](F_star_plus_v3_19.lean#L5289) | Core `A1–A3` + `NoCGN` + (`NoBrute` or `WF` or `Cut + UniqueGM`) | Unique necessary ground `u` with `∀ Z, ¬ M.G w0 Z (fun x => x = u)` |
| **Omnipotent & Uncapped** | [`CanBring`](F_star_plus_v3_19.lean#L8617-L8622), [`ModalPlenitude`](F_star_plus_v3_19.lean#L8627-L8628), [`omnipotent_of_plenitude`](F_star_plus_v3_19.lean#L8645-L8657), [`stone_paradox_blocked`](F_star_plus_v3_19.lean#L9163), [`noCap_of_fg`](F_star_plus_v3_19.lean#L12700-L12705) | `ModalPlenitude` (+ `LimitRequiresExternalDep` for `NoCap`) | **0 axioms**; necessity of modal `A2` proved (`omnipotent_needs_modal_A2`); countermodel `mcear_not_plenitude` |
| **Omniscient (Stratified)** | [`Omniscient`](F_star_plus_v3_19.lean#L8841-L8858), [`omniscient_of_pk`](F_star_plus_v3_19.lean#L8854-L8858), [`grim_no_set_of_all_truths`](F_star_plus_v3_19.lean#L8867-L8869) | `PracticalKnowledge` / `PK2` (no reification of truths into `D`, blocking Grim/Cantor) | **0 axioms**; world-relative (`knowledge_is_contingent`, no classical divine simplicity) |
| **Perfectly Good (2 Routes)** | **Route 1:** [`PerfectlyGood`](F_star_plus_v3_19.lean#L8885-L8900), [`good_of_rational`](F_star_plus_v3_19.lean#L8896-L8900)<br>**Route 2:** [`PrivativeTheory`](F_star_plus_v3_19.lean#L10511-L10566), [`law_symmetry_broken`](F_star_plus_v3_19.lean#L10523-L10529), [`good_of_privative`](F_star_plus_v3_19.lean#L10549-L10554), [`maximally_evil_contradicts_aseity`](F_star_plus_v3_19.lean#L10561-L10566) | **Route 1:** `RationalNoDefect` (Swinburne)<br>**Route 2:** `PrivativeTheory` + `EndsPositive` (generalized to any finite ratio `c` in `law_asymmetry_bounded`, `§167`) | **0 axioms** in both routes; independence proved by `evil_maker_countermodel` (`#L9086`), `mirror_theory` (`#L10580`), `s311_mut_Priv` (`#L11037`) |
| **Master 5-Floor Theorems** | [`supreme_profile_theorem_dn`](F_star_plus_v3_19.lean#L8937-L8955), [`supreme_profile_theorem`](F_star_plus_v3_19.lean#L8957-L8964), [`encierro_v310`](F_star_plus_v3_19.lean#L8967-L8975), [`supreme314_theorem`](F_star_plus_v3_19.lean#L12713-L12722) | `Premises310C` / `Premises311` + `LimitRequiresExternalDep` | Constructive **0 axioms** (`_dn`); rejecting the profile entails at least one of 12 named costs (`encierro_v310`) |

---

## 3. The Open-Bar Naturalism Theorem (§168): Two Disjoint Minimal Inconsistent Cores

`open_bar_inconsistent` (0 axioms) refutes the full `OpenBarNaturalism` conjunction. Because the full conjunction is **doubly over-refuted** (`open_bar_doubly_refuted`), the file proves exact minimality for **two disjoint cores** (`cores_independent`): dropping any single piece from either core yields an explicit consistent model in Lean 4.

| Core | Pieces | Contradiction (`⊥`) | Minimality (`core1_minimal` / `core2_minimal`) |
|---|---|---|---|
| **Core 1 (The Pincer)** | `WF`, contingency (`STCont ∧ ST st`), `LocalPSR` | `open_bar_core` (**0 axioms**) | Drop `WF` → Carroll regress model. Drop `LocalPSR` → `M_BruteWF` (brute facts). Drop contingency → `M_NecPhys` (necessary physical entity). All three still satisfy `nChance`, induction, `ZAB1`, `natExhausts`. |
| **Core 2 (Induction / Bearer)** | `InductiveReliability` (`k+2 ≤ n`), `natExhausts`, `A3`, `STPrem`, **BRIDGE** `MeasureBorne` | `open_bar_second_core` (**choice-free**) | Drop **BRIDGE** → Carroll + `pOrder`. Drop induction → Carroll + uniform measure. Drop `natExhausts` → `M_Anchor` (non-physical necessary bearer). Drop `STPrem` → `M_Anchor` (Oppy's necessary physical initial state). Drop `A3` → `M_SelfG` (self-grounding). |

> **Explicit honesty:** Dropping `WF` alone still hits Core 2 **only conditionally on the declared bridge `MeasureBorne`**. No verified rival text affirms `MeasureBorne`, and Sean Carroll explicitly denies it (*arXiv:1802.02231v2*, p. 14).

---

## 4. The Side-by-Side Bill (§0.4 / `comparative_bill`)

| Dimension | Consistent Naturalist's Bill | `F*+` Theist's Bill |
|---|---|---|
| **Selection of `w0`** | Brute selection, or an arbitrary threshold costing ~`log N` bits (`threshold_naming_cost`, `pointing_cost`) | **Primitive free choice** counted as explanation — **premise, not theorem** (`tie_no_contrastive`) |
| **Inductive reliability** | Non-invariant measure **without a bearer** (Carroll p. 14, `carroll_reliability_price`), or deny induction, or deny `MeasureBorne` (`papineau_survivor`) | Borne measure, **only via the declared bridge `MeasureBorne`** |
| **Modal / Collapse** | `¬WF` (regress), or individual brute fact (`¬LocalPSR`), or necessary physical reality (`¬Cont`, Spinoza: `spinoza_rowe_collapse`) | **Indeterministic grounding link** (`theorem2a_no_necessitating_grounding`, `ground_power_not_chancy`): if goodness determined choice, theism would suffer the exact same modal collapse (Rowe) |
| **Ground's knowledge** | — | **Contingent**, world-relative (`knowledge_is_contingent`); **no classical divine simplicity** |
| **Complexity** | Table or threshold costing ~`log N` bits | **Low complexity of an agential ground (Dawkins): PREMISE, not theorem** (`zab_constant_no_pointing`) |
| **Value / Evil** | `¬AsymDep` / `¬AsymDepBounded`: bearerless evil `(0, s)` or unbounded disvalue per finite capacity (`law_asymmetry_bounded`, Foot) | `AsymDep` **via an explicit axiological bridge** (having a capacity counts as a good) |
| **Uniqueness** | Whole remains undetermined (`pearl_unified`) | Uniqueness comes from **our** necessity premise `Nec` (`fix_unique`) |

---

## 5. Prior Art & Intellectual Honesty

- **Direct prior art in Lean 4:** **Alessio Montagner**, *"A Contingency Argument without the PSR"* (Zenodo, 2026, `doi:10.5281/zenodo.18253994`) and *"From Possibility to Divinity: A Machine-Checked PSR-Free Cosmological Argument"* (Zenodo, 2026, `doi:10.5281/zenodo.20772373`). Montagner precedes `F*+` in mechanically verifying a cosmological argument in Lean 4. `F*+` does not claim priority there; its contribution is the Kripke-grounding premise-vs-cost map, explicit mutant/countermodel matrix per rival corpus, `#print axioms` stratification (constructive / choice-free / classical), and side-by-side bill.
- **Methodological precedent:** Christoph Benzmüller & Bruno Woltzenlogel Paleo, *"Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated Theorem Provers"*, ECAI 2014 (`doi:10.3233/978-1-61499-419-0-93`).
- **What remains cheap or unachieved** is documented explicitly in Section 10 of [`paper/the_humean_pincer_en.md`](paper/the_humean_pincer_en.md) and [`paper/ABSTRACT_v3_19.md`](paper/ABSTRACT_v3_19.md): likelihood ties remain irreducible, rigidity without qualitative twins remains cheap (`MRig`), `MeasureBorne` and the axiological bridge remain declared bridges (not theorems), intentional agency of selection is not derived, and **no consistent exit is closed**.

---

## 6. Independent Verification

[`F_star_plus_v3_19.lean`](F_star_plus_v3_19.lean) has **zero imports** and **zero external dependencies** (no Mathlib, no Lake packages). Anyone can verify it directly:

```sh
git clone https://github.com/omgagi/the-humean-pincer.git
cd the-humean-pincer
./verify.sh
```

Or run Lean 4 directly:

```sh
lean F_star_plus_v3_19.lean
```

- **Target toolchain:** Pure Lean `4.36.0` (standard kernel only).
- **SHA-256 of `F_star_plus_v3_19.lean`:**
  `7dee4b5196365d96137e1a22185479ccbfb113a59bacdce4a9f8d34c5e09a460`

---

## Repository Contents

| Path | Description |
|---|---|
| [`F_star_plus_v3_19.lean`](F_star_plus_v3_19.lean) | Complete pure Lean 4 formalization (`15,849` lines, `951` theorems, `0 sorry`, `0` custom axioms) |
| [`paper/the_humean_pincer_en.md`](paper/the_humean_pincer_en.md) | Full English working paper with theorem index, corpus citations, DOIs, bridges, and side-by-side bill |
| [`paper/la_tenaza_humeana_es.md`](paper/la_tenaza_humeana_es.md) | Companion Spanish working paper (*La Tenaza Humeana*) |
| [`paper/ABSTRACT_v3_19.md`](paper/ABSTRACT_v3_19.md) | Verbatim v3.19 technical summary |
| [`verify.sh`](verify.sh) | Reproducible integrity, zero-`sorry`, zero-custom-axiom, and Lean compilation verifier |
| [`SHA256SUMS`](SHA256SUMS) | SHA-256 manifest of all repository artifacts |
| [`LICENSE`](LICENSE) | MIT License |
