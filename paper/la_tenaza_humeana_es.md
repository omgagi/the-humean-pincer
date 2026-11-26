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

## 2. Los dos núcleos mínimos inconsistentes del naturalismo de barra libre (`§168`)

No afirmamos minimalidad de la conjunción completa — sería falsa porque la Tenaza sola ya da `⊥`. Lo demostrado es la minimalidad exacta de sus dos núcleos disjuntos:

| Núcleo | Piezas | Contradicción (`⊥`) | Minimalidad (quitar 1 pieza ⇒ modelo consistente) |
|---|---|---|---|
| **Núcleo 1 (Tenaza)** | `WF`, contingencia (`STCont ∧ ST st`), `LocalPSR` | `open_bar_core` (**0 axiomas**) | `core1_minimal`: sin `WF` → `M_Carroll_Local` (regreso); sin `LocalPSR` → `M_BruteWF` (hechos brutos); sin contingencia → `M_NecPhys` (lo físico necesario). Los tres modelos satisfacen además `nChance`, inducción (`pOrder`), `ZAB1` y `natExhausts`. |
| **Núcleo 2 (Inducción / portador)** | `InductiveReliability` (`k+2 ≤ n`), `natExhausts`, `A3`, `STPrem`, **PUENTE** `MeasureBorne` | `open_bar_second_core` (**sin elección**) | `core2_minimal`: sin **PUENTE** → Carroll + `pOrder`; sin inducción → Carroll + medida uniforme; sin `natExhausts` → `M_Anchor` (portador necesario no físico); sin `STPrem` → `M_Anchor` (estado inicial físico necesario de Oppy); sin `A3` → `M_SelfG` (autofundamentación). |

> **Honestidad explícita:** la rama sin `WF` (`open_bar_second_core`) depende del **PUENTE** `MeasureBorne`. Ninguna cita verificada del rival lo afirma, y Sean Carroll (*arXiv:1802.02231v2*, p. 14) lo niega expresamente.

---

## 3. Factura lado a lado (`§0.4`, `comparative_bill`)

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

## 4. Resultados clave adicionales (`§150–§167`)

- **Inducción (`§150–§152`):** bajo medida uniforme con `k + 2 ≤ n`, la inducción no es fiable (`uniform_no_induction`). Toda medida fiable es no invariante (`reliable_prefers_order`, con `LawSet dec k` fijado antes y con independencia de `p`). Con `A3` y `STPrem`, el trilema inductivo (`induction_trilemma`) fuerza: inducción no fiable, selector no invariante sin portador, o portador no físico y constructivamente necesario.
- **Asimetría acotada del valor (`§167`):** `law_asymmetry_bounded` (sin elección) generaliza `AsymDep` a toda razón finita `c` (`s ≤ c · g`), con mutantes explícitos (`bounded_mutant_bearerless`, `bounded_mutant_unbounded_c`). Negarla para todo `c` exige mal sin portador o disvalor ilimitado por capacidad finita.
- **Punto fijo (`§156`, `pearl_unified`):** ciclos, regresos, raíces contingentes y mal primario admiten dos o más soluciones de existencia; solo `WF` con toda raíz necesaria da unicidad (`fix_unique`).
- **Spinoza y Rowe (`§158`, `§161`):** `spinoza_rowe_collapse` (**0 axiomas**) muestra que el colapso modal golpea de forma **simétrica** tanto al determinismo impersonal como al agente determinado por la bondad.
- **Corpus citados (`§165–§166`):** Carroll (*arXiv:1802.02231v2* p. 14: asume el cuerno II, consistente), Papineau (*SEP* 2020: `papineau_retracts` condicional al PUENTE, `papineau_survivor` consistente sin el PUENTE), Foot (*Natural Goodness* 2001, verificada solo en fuentes secundarias concordantes: `foot_law_incompatible`), Oppy (`oppy_full_price`, `oppy_corpus_consistent`), Dasgupta (`dasgupta_is_A2` definicional, `dasgupta_survivor` vivo en el piso 2), Schmid, Bliss, Oberle y Pearce.

---

## 5. Precedentes, límites y lo que no se logró

- **Precedente directo en Lean 4:** **Alessio Montagner**, *"A Contingency Argument without the PSR"* (`doi:10.5281/zenodo.18253994`) y *"From Possibility to Divinity"* (`doi:10.5281/zenodo.20772373`), Zenodo 2026. `F*+` no reclama prioridad en la verificación mecánica de argumentos cosmológicos; su aporte es el mapa de premisas frente a costes con contramodelos/mutantes, estratificación `#print axioms` y factura bilateral. Precedente metodológico: Benzmüller y Woltzenlogel Paleo (*ECAI* 2014, `doi:10.3233/978-1-61499-419-0-93`).
- **Lo que sigue abierto y declarado sin adornos:** ninguna salida está cerrada; `MeasureBorne` y el puente axiológico siguen siendo **PUENTES**; las citas de Foot provienen de fuentes secundarias concordantes; el empate de verosimilitud sigue siendo irreducible; la agencia intencional de la selección no se demuestra; la baja complejidad agencial (Dawkins) es premisa; la rigidez sin gemelos cualitativos (`MRig`) sigue siendo barata (y no se afirma medida cero, falsa en el análogo de Erdős–Rényi 1963).

Para el mapa completo fila por fila de los refugios, la clasificación completa `#print axioms` y la bibliografía con DOIs verificados, véase [`ABSTRACT_v3_19.md`](ABSTRACT_v3_19.md) y [`the_humean_pincer_en.md`](the_humean_pincer_en.md).
