# La Tenaza Humeana: Un mapa verificado a máquina de las salidas del argumento de la contingencia en Lean 4

**Autor:** Ivan D. Lozada
**Versión:** `F*+ v3.19` (Documento de trabajo, noviembre de 2026)
**Artefacto verificado a máquina:** [`../F_star_plus_v3_19.lean`](../F_star_plus_v3_19.lean) (`15,849` líneas, `951` teoremas, `170` secciones, Lean `4.36.0` puro, sin Mathlib, sin imports, sin `sorry`, sin axiomas propios y sin `open Classical` global)
**Versión en inglés:** [`the_humean_pincer_en.md`](the_humean_pincer_en.md) · **Resumen técnico verbatim:** [`ABSTRACT_v3_19.md`](ABSTRACT_v3_19.md)

---

## Resumen

Presentamos **F\*+ (`v3.19`)**, una formalización autocontenida en Lean 4 puro (`15,849` líneas, `951` teoremas, `0 sorry`, `0` axiomas propios) que traza el mapa deductivo, los contramodelos de independencia y el coste filosófico exacto de cada salida del argumento modal de la contingencia sobre marcos de Kripke arbitrarios con fundamentación plural.

**Tesis central:** La lógica pura no demuestra la existencia de Dios sin premisas; toda renuncia individual es consistente y tiene un modelo explícito dentro del archivo. Lo que sí queda demostrado como teorema es la refutación del **naturalismo de barra libre** (`open_bar_inconsistent`, `§168`) — el paquete que pretende conservar a la vez fundamentación bien fundada (`WellFounded`), contingencia de lo físico (`STCont`), explicación científica local (`LocalPSR`), fiabilidad inductiva (`InductiveReliability`), exhaustividad naturalista (`natExhausts`) y el puente explícitamente declarado de que una medida objetiva no invariante exige un portador (`MeasureBorne`).

Probamos que dicha conjunción está **doblemente sobrerrefutada** (`open_bar_doubly_refuted`) por **dos núcleos mínimos inconsistentes disjuntos** (`cores_independent`):

1. **Núcleo 1 — La Tenaza Humeana (`open_bar_core`, 0 axiomas; `hume_wf_retracts`, 7 líneas, 0 axiomas):** fundamentación bien fundada, contingencia y explicación local dan `⊥` constructivamente, sin axiomas clásicos y sin fusiones conjuntistas. Quitar cualquiera de sus tres piezas restaura la consistencia (`core1_minimal`).
2. **Núcleo 2 — Inducción y portador (`open_bar_second_core`, sin elección):** fiabilidad inductiva (`k + 2 ≤ n`), exhaustividad naturalista, `A3`, `STPrem` y el **PUENTE** declarado `MeasureBorne` dan `⊥`. Quitar cualquiera de sus cinco piezas restaura la consistencia (`core2_minimal`).

Cada naturalismo consistente sobrevive pagando un cartel concreto con nombre — y el teísmo de `F*+` muestra su propia factura **lado a lado** con el mismo rigor (`§0.4`, `comparative_bill`).

---

## 1. La Tenaza Humeana (`hume_wf_retracts`, 7 líneas, 0 axiomas)

En las líneas `13021–13030` de [`F_star_plus_v3_19.lean`](../F_star_plus_v3_19.lean#L13021-L13030), las dos tesis del propio David Hume —*"Whatever is may not be"* (*Enquiry* 12.28) y su máxima causal de febrero de 1754 (*"I never asserted so absurd a Proposition as that any thing might arise without a Cause"*, puenteada como `IndPSR M w0`)— junto con `WellFounded (inducedSG M w0)` y un ente existente `a` producen `False` constructivamente con **0 axiomas**:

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

El corpus de Hume sigue siendo **consistente** (`hume_corpus_consistent`) porque toma la salida de Cleanthes (*Dialogues* IX, §§9.8–9.9): `¬WF` y `¬A2` (regreso descendente sin donante, `hume_no_donor`).

---

## 2. Demostraciones condicionales del perfil de cinco pisos: Incausado, Omnipotente, Omnisciente y Perfectamente Bueno (`§32`, `§81–§84`, `§93`, `§113`)

Además de trazar el mapa de salidas escépticas, [`F_star_plus_v3_19.lean`](../F_star_plus_v3_19.lean) formaliza demostraciones condicionales —haciendo explícita cada premisa y probando su independencia con contramodelos— de la existencia y unicidad de un fundamento **incausado, omnipotente, omnisciente y perfectamente bueno** (`SupremeProfile` / `Profile314`). El núcleo constructivo de cada atributo usa **cero axiomas clásicos** (`0` axiomas).

### 2.1 Incausado (`§32`, `§50`, `§67`)
- **[`uncaused_routeA`](../F_star_plus_v3_19.lean#L3314-L3328):** a partir del núcleo `A1–A3`, `NoContingentGroundsNecessary` (`NoCGN`) y `NoBruteNecessaryMultiplicity` (`NoBrute`), demuestra que existe un único ser necesario `u` que fundamenta toda la realidad contingente (`Cont w0`) y **al que ninguna pluralidad fundamenta** (`∀ Z, ¬ M.G w0 Z (fun x => x = u)`). Ese es el sentido formal exacto de «incausado».
- **Rutas alternativas:** [`uncaused_routeB`](../F_star_plus_v3_19.lean#L3345) sustituye `NoBrute` por `WellFounded (inducedSG M w0)`, y [`routeC`](../F_star_plus_v3_19.lean#L5289) obtiene un miembro necesario no causado desde `Cut + UniqueGM` sin `WF`, `NoBrute` ni `GDG`. El teorema [`first_ground_theorem`](../F_star_plus_v3_19.lean#L7279) reúne los nueve primitivos mínimos en un único `FirstGround` consistente ([`first_ground_premises_consistent`](../F_star_plus_v3_19.lean#L7518)).

### 2.2 Omnipotente y sin tope (`§81`, `§85`, `§113`)
- **Definiciones ([`F_star_plus_v3_19.lean:8617–8628`](../F_star_plus_v3_19.lean#L8617-L8628)):**
  - `CanBring M w0 u p`: existe un mundo posible `v` (`v = w0 ∨ M.R w0 v`) en el que vale `p v`, existe `u` y todo lo contingente de `v` se funda únicamente en `u` (`SoleSource M v u`).
  - `Omnipotent M w0 u := ∀ p, PossibleSt M w0 p → CanBring M w0 u p` (todo estado posible está en el poder de `u`).
  - Premisa puente explícita `ModalPlenitude M w0`: en todo mundo accesible `v` rigen `AxA2 v`, `DistDownCont M v` y todo miembro de un fundamento es necesario en `w0`.
- **[`omnipotent_of_plenitude`](../F_star_plus_v3_19.lean#L8645-L8657) (0 axiomas):** demuestra constructivamente que el fundamento único necesario bajo `ModalPlenitude` es `Omnipotent`.
- **[`omnipotent_needs_modal_A2`](../F_star_plus_v3_19.lean#L8661-L8670) (0 axiomas):** prueba la necesidad del componente modal de `A2` (contramodelos [`mcear_not_plenitude`](../F_star_plus_v3_19.lean#L8717) y [`sp_mut_Plenitude`](../F_star_plus_v3_19.lean#L9948)). Además, [`stone_paradox_blocked`](../F_star_plus_v3_19.lean#L9163) bloquea la paradoja de la piedra y [`noCap_of_fg`](../F_star_plus_v3_19.lean#L12700-L12705) prueba `NoCap M w0 u` (sin tope de poder) bajo `LimitRequiresExternalDep`.

### 2.3 Omnisciente estratificado (`§82`, `§92`)
- **Definiciones ([`F_star_plus_v3_19.lean:8841–8869`](../F_star_plus_v3_19.lean#L8841-L8869)):** las proposiciones viven en `p : M.W → Prop` (tipo superior a `D`), bloqueando la paradoja de Grim/Cantor ([`grim_no_set_of_all_truths`](../F_star_plus_v3_19.lean#L8867-L8869), **0 axiomas**).
- **[`omniscient_of_pk`](../F_star_plus_v3_19.lean#L8854-L8858) (0 axiomas)** y **[`omniscientC_of_pk2`](../F_star_plus_v3_19.lean#L10471):** derivan `Omniscient` (`∀ p, p w0 → K w0 u p`) desde la premisa explícita de conocimiento práctico `PracticalKnowledge` / `PK2`. Con facticidad (`FactiveK`), conoce exactamente las verdades ([`omniscient_exact`](../F_star_plus_v3_19.lean#L8861-L8863)). Como se declara en `§0.4`, ese conocimiento es relativo a mundo (`knowledge_is_contingent`), sin asumir simplicidad divina clásica.

### 2.4 Perfectamente bueno: dos demostraciones independientes (`§83`, `§93`, `§167`)
`PerfectlyGood M w0 Bad Wills u := ∀ p, Wills w0 u p → ¬ Bad p` ([`#L8885–L8887`](../F_star_plus_v3_19.lean#L8885-L8887)): `u` nunca quiere intencionalmente lo malo. El código demuestra este atributo por **dos vías independientes de 0 axiomas**, cada una con su contramodelo de independencia:

1. **Primera demostración — Racionalidad sin carencia externa ([`good_of_rational`](../F_star_plus_v3_19.lean#L8896-L8900), 0 axiomas):** dadas su omnisciencia (`Omniscient`), su carácter incausado (`∀ Z, ¬ M.G w0 Z (fun y => y = u)`) y la premisa axiológica explícita y negable `RationalNoDefect` (Swinburne: un agente sin influencia externa no quiere lo que sabe que es malo), se sigue `PerfectlyGood`. Negar la premisa es consistente y está atestiguado por [`evil_maker_countermodel`](../F_star_plus_v3_19.lean#L9086) (con coste [`rnd_cost`](../F_star_plus_v3_19.lean#L8906)).
2. **Segunda demostración — Teoría privativa del mal ([`good_of_privative`](../F_star_plus_v3_19.lean#L10549-L10554) y [`maximally_evil_contradicts_aseity`](../F_star_plus_v3_19.lean#L10561-L10566), 0 axiomas):** define el mal como privación de un bien (`Privation`, `PrivativeTheory`), prueba [`law_symmetry_broken`](../F_star_plus_v3_19.lean#L10523-L10529) (**0 axiomas**: la teoría privativa no admite su espejo) y, junto con `EndsPositive` (un agente sin carencia `¬ Lacks M w0 u` no toma una pura privación como fin), demuestra tanto `PerfectlyGood` como `¬ MaximallyEvil`. La independencia se verifica con [`mirror_theory`](../F_star_plus_v3_19.lean#L10580) y [`s311_mut_Priv`](../F_star_plus_v3_19.lean#L11037). En `v3.19` (`§167`), `law_asymmetry_bounded` generaliza la asimetría a toda cota finita `c`.

### 2.5 Teoremas maestros de los cinco pisos (`§84`, `§113`)
- **[`supreme_profile_theorem_dn`](../F_star_plus_v3_19.lean#L8937-L8955) (0 axiomas)** y **[`supreme_profile_theorem`](../F_star_plus_v3_19.lean#L8957-L8964):** demuestran la existencia y unicidad de `u` con `SupremeProfile` (`FirstGround ∧ Omnipotent ∧ Omniscient ∧ PerfectlyGood`).
- **[`supreme314_theorem`](../F_star_plus_v3_19.lean#L12713-L12722) (sin elección):** bajo la vía privativa (`Premises311`) más `LimitRequiresExternalDep`, demuestra la existencia y unicidad de `u` con `Profile314` (los cinco pisos más `NoCap`).
- **[`encierro_v310`](../F_star_plus_v3_19.lean#L8967-L8975):** demuestra que negar la existencia y unicidad del perfil supremo obliga a pagar al menos uno de **12 precios explícitamente nombrados** (`CostA3`, `CostA2`, `CostST`, `CostGDG`, `CostNB`, `CostDD`, `CostCL`, `CostDic`, `CostCh`, `CostPlen`, `CostPK` o `CostRND`).

---

## 3. Los dos núcleos mínimos inconsistentes del naturalismo de barra libre (`§168`)

No afirmamos minimalidad de la conjunción completa — sería falsa porque la Tenaza sola ya da `⊥`. Lo demostrado es la minimalidad exacta de sus dos núcleos disjuntos:

| Núcleo | Piezas | Contradicción (`⊥`) | Minimalidad (quitar 1 pieza ⇒ modelo consistente) |
|---|---|---|---|
| **Núcleo 1 (Tenaza)** | `WF`, contingencia (`STCont ∧ ST st`), `LocalPSR` | `open_bar_core` (**0 axiomas**) | `core1_minimal`: sin `WF` → `M_Carroll_Local` (regreso); sin `LocalPSR` → `M_BruteWF` (hechos brutos); sin contingencia → `M_NecPhys` (lo físico necesario). Los tres modelos satisfacen además `nChance`, inducción (`pOrder`), `ZAB1` y `natExhausts`. |
| **Núcleo 2 (Inducción / portador)** | `InductiveReliability` (`k+2 ≤ n`), `natExhausts`, `A3`, `STPrem`, **PUENTE** `MeasureBorne` | `open_bar_second_core` (**sin elección**) | `core2_minimal`: sin **PUENTE** → Carroll + `pOrder`; sin inducción → Carroll + medida uniforme; sin `natExhausts` → `M_Anchor` (portador necesario no físico); sin `STPrem` → `M_Anchor` (estado inicial físico necesario de Oppy); sin `A3` → `M_SelfG` (autofundamentación). |

> **Honestidad explícita:** la rama sin `WF` (`open_bar_second_core`) depende del **PUENTE** `MeasureBorne`. Ninguna cita verificada del rival lo afirma, y Sean Carroll (*arXiv:1802.02231v2*, p. 14) lo niega expresamente.

---

## 4. Factura lado a lado (`§0.4`, `comparative_bill`)

| Eje | Factura del ateo (naturalista consistente) | Factura del teísta `F*+` |
|---|---|---|
| **Selección de `w0`** | Selección bruta, o umbral arbitrario de unos `log N` bits (`threshold_naming_cost`, `pointing_cost`) | **Elección libre primitiva** que cuenta como explicación — **premisa, no teorema** (`tie_no_contrastive`) |
| **Fiabilidad inductiva** | Medida no invariante **sin portador** (Carroll p. 14, `carroll_reliability_price`), o negar la inducción, o negar el PUENTE (`papineau_survivor`) | Medida con portador, **solo vía el PUENTE `MeasureBorne`** |
| **Estructura modal** | `¬WF` (regreso), o hecho bruto individual (`¬LocalPSR`), o lo físico necesario (Spinoza: `spinoza_rowe_collapse`) | **Enlace indeterminista** (`theorem2a_no_necessitating_grounding`, `ground_power_not_chancy`): si la bondad determinara la elección, colapsaría igual (Rowe) |
| **Conocimiento del fundamento** | — | **Contingente**, relativo a mundo (`knowledge_is_contingent`); **sin simplicidad divina clásica** |
| **Complejidad** | Tabla o umbral de unos `log N` bits | **Complejidad baja del fundamento agencial (Dawkins): PREMISA**, no teorema (`zab_constant_no_pointing`) |
| **Valor / Mal** | `¬AsymDep` o `¬AsymDepBounded`: mal sin portador `(0, s)` o disvalor ilimitado por capacidad finita (`law_asymmetry_bounded`, Foot) | `AsymDep` **vía PUENTE axiológico declarado** |
| **Unicidad** | Indeterminación del todo (`pearl_unified`) | La unicidad la da **nuestra** premisa `Nec` (`fix_unique`) |

---

## 5. Resultados clave adicionales (`§150–§167`)

- **Inducción (`§150–§152`):** bajo medida uniforme con `k + 2 ≤ n`, la inducción no es fiable (`uniform_no_induction`). Toda medida fiable es no invariante (`reliable_prefers_order`, con `LawSet dec k` fijado antes y con independencia de `p`). Con `A3` y `STPrem`, el trilema inductivo (`induction_trilemma`) fuerza: inducción no fiable, selector no invariante sin portador, o portador no físico y constructivamente necesario.
- **Asimetría acotada del valor (`§167`):** `law_asymmetry_bounded` (sin elección) generaliza `AsymDep` a toda razón finita `c` (`s ≤ c · g`), con mutantes explícitos (`bounded_mutant_bearerless`, `bounded_mutant_unbounded_c`). Negarla para todo `c` exige mal sin portador o disvalor ilimitado por capacidad finita.
- **Punto fijo (`§156`, `pearl_unified`):** ciclos, regresos, raíces contingentes y mal primario admiten dos o más soluciones de existencia; solo `WF` con toda raíz necesaria da unicidad (`fix_unique`).
- **Spinoza y Rowe (`§158`, `§161`):** `spinoza_rowe_collapse` (**0 axiomas**) muestra que el colapso modal golpea de forma **simétrica** tanto al determinismo impersonal como al agente determinado por la bondad.
- **Corpus citados (`§165–§166`):** Carroll (*arXiv:1802.02231v2* p. 14: asume el cuerno II, consistente), Papineau (*SEP* 2020: `papineau_retracts` condicional al PUENTE, `papineau_survivor` consistente sin el PUENTE), Foot (*Natural Goodness* 2001, verificada solo en fuentes secundarias concordantes: `foot_law_incompatible`), Oppy (`oppy_full_price`, `oppy_corpus_consistent`), Dasgupta (`dasgupta_is_A2` definicional, `dasgupta_survivor` vivo en el piso 2), Schmid, Bliss, Oberle y Pearce.

---

## 6. Precedentes, límites y lo que no se logró

- **Precedente directo en Lean 4:** **Alessio Montagner**, *"A Contingency Argument without the PSR"* (`doi:10.5281/zenodo.18253994`) y *"From Possibility to Divinity"* (`doi:10.5281/zenodo.20772373`), Zenodo 2026. `F*+` no reclama prioridad en la verificación mecánica de argumentos cosmológicos; su aporte es el mapa de premisas frente a costes con contramodelos/mutantes, estratificación `#print axioms` y factura bilateral. Precedente metodológico: Benzmüller y Woltzenlogel Paleo (*ECAI* 2014, `doi:10.3233/978-1-61499-419-0-93`).
- **Lo que sigue abierto y declarado sin adornos:** ninguna salida está cerrada; `MeasureBorne` y el puente axiológico siguen siendo **PUENTES**; las citas de Foot provienen de fuentes secundarias concordantes; el empate de verosimilitud sigue siendo irreducible; la agencia intencional de la selección no se demuestra; la baja complejidad agencial (Dawkins) es premisa; la rigidez sin gemelos cualitativos (`MRig`) sigue siendo barata (y no se afirma medida cero, falsa en el análogo de Erdős–Rényi 1963).

Para el mapa completo fila por fila de los refugios, la clasificación completa `#print axioms` y la bibliografía con DOIs verificados, véase [`ABSTRACT_v3_19.md`](ABSTRACT_v3_19.md) y [`the_humean_pincer_en.md`](the_humean_pincer_en.md).
