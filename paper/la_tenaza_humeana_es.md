# La Tenaza Humeana: Un mapa verificado a máquina de las salidas del argumento de la contingencia en Lean 4

**Autor:** Ivan D. Lozada
**Versión del código:** `F*+ v3.19` · Documento de trabajo, noviembre de 2026 · Edición revisada del texto
**Artefacto verificado a máquina:** [`../F_star_plus_v3_19.lean`](../F_star_plus_v3_19.lean) (`15 849` líneas, `951` teoremas, `170` secciones, Lean `4.36.0` puro, sin Mathlib, sin imports, sin `sorry`, sin axiomas propios y sin `open Classical` global)
**Texto original en inglés:** [versión del repositorio](the_humean_pincer_en.md) · **Resumen técnico:** [`ABSTRACT_v3_19.md`](ABSTRACT_v3_19.md)

---

## Resumen

Presentamos **F\*+ (`v3.19`)**, una formalización autocontenida en Lean 4 que estudia el argumento modal de la contingencia mediante modelos de Kripke con fundamentación plural. Un ente es contingente si existe en el mundo considerado y deja de existir en al menos un mundo accesible. El archivo permite identificar qué premisas bastan para cada conclusión y construir modelos en los que se omite una de ellas.

El trabajo desarrolla dos argumentos. En el primero, las premisas reunidas en `Premises311` bastan para demostrar que un único ser satisface el perfil de primer fundamento, con omnipotencia, conocimiento y bondad en los sentidos definidos en el modelo (`supreme311_theorem`). En el segundo, `open_bar_inconsistent` prueba que el paquete de supuestos denominado «naturalismo de barra libre» es inconsistente. La contradicción se obtiene de dos maneras.

`open_bar_doubly_refuted` reúne las dos derivaciones. Cada núcleo es mínimo respecto de las piezas indicadas. Para cada pieza existe un modelo que satisface las restantes **de ese núcleo**.

1. **Fundamentación y contingencia.** `open_bar_core` deriva una contradicción a partir de la buena fundación, la contingencia de lo físico con un testigo físico, y el principio de explicación local `LocalPSR`. La sección 1 expone el teorema relacionado `hume_wf_retracts`, formulado para todo ente existente.
2. **Inducción y portador.** `open_bar_second_core` deriva una contradicción a partir de la fiabilidad inductiva en el modelo (`k + 2 ≤ n`), la exhaustividad naturalista, `A3`, `STPrem` y `MeasureBorne`. Esta última premisa exige un portador para la medida no invariante considerada.

La sección 3 compara las premisas que asume el modelo teísta con las que conservan los contramodelos naturalistas. Las hipótesis filosóficas se leen en el enunciado de cada teorema. La indicación «0 axiomas» se refiere a las dependencias que declara Lean para la demostración.

### Del fundamento necesario a sus atributos

¿En qué condiciones se sigue que existe un ser incausado, omnipotente y perfectamente bueno? En este modelo, fundamentar algo significa dar razón de su existencia. Un fundamento puede ser anterior en el orden de la explicación aunque no haya un primer instante de tiempo.

El núcleo `A1–A3` parte de que algo es contingente, que toda pluralidad no vacía de entes contingentes tiene un fundamento y que los miembros de ese fundamento existen y son externos a la pluralidad fundada. De ahí se obtiene un fundamento no vacío de todo lo contingente cuyos miembros son necesarios. La pregunta por un único ser que reúna los atributos requiere premisas adicionales.

- **Incausado.** La ruta A añade que lo contingente no fundamenta lo necesario y que no hay multiplicidad bruta de seres necesarios. Se obtiene un único ser necesario que fundamenta todo lo contingente. Ninguna pluralidad lo fundamenta a él. [Teorema `uncaused_routeA`](../F_star_plus_v3_19.lean#L3312-L3321)
- **Omnipotente.** El modelo considera que un ser puede producir un estado si este se da en un mundo actual o accesible en el que ese ser existe y es la única fuente de lo contingente. Una vía suficiente parte de que el ser ya es la única fuente en el mundo actual, existe en todos los mundos accesibles, satisface la condición de unicidad indicada en el teorema y se cumplen `A3` y la plenitud modal. Entonces su poder abarca cada estado posible en ese sentido. [Definiciones y prueba](../F_star_plus_v3_19.lean#L8612-L8658)
- **Perfectamente bueno.** Aquí significa que el ser nunca quiere algo malo. Una vía supone que el ser es omnisciente, que nada lo fundamenta y que un agente en esas condiciones no quiere lo que sabe que es malo. Otra vía concibe el mal como privación de un bien y supone que un agente sin carencias no elige una pura privación como fin. [Vía de la racionalidad](../F_star_plus_v3_19.lean#L8883-L8900) · [Vía de la privación](../F_star_plus_v3_19.lean#L10534-L10554)

El resultado conjunto importa porque tres pruebas sobre sujetos distintos no bastarían. Bajo las diez hipótesis de `Premises311`, `supreme311_theorem` establece que **un mismo ser**, y solo uno, satisface el perfil completo. La prueba conjunta usa la vía de la privación para la bondad. Entre sus premisas figuran principios sobre agencia, conocimiento práctico, valor y fines. [Premisas, perfil y demostración conjunta](../F_star_plus_v3_19.lean#L10622-L10676)

---

## 1. La Tenaza Humeana (`hume_wf_retracts`)

Nuestra reconstrucción introduce dos decisiones de interpretación. En la *Enquiry* (§12.28), Hume sostiene que podemos concebir la inexistencia de aquello que existe. Lo representamos mediante `mayNotBe`: para cada ente existente hay un mundo accesible donde ese ente no existe. En la carta a John Stewart de febrero de 1754, Hume habla de que algo *surja* sin causa. Mediante `causalMaxim` interpretamos ese pasaje como una tesis sobre la fundamentación de **todo ente contingente**, incluidos aquellos que nunca comenzaron a existir. Estas decisiones están documentadas en [`HumeCorpus`](../F_star_plus_v3_19.lean#L13001-L13017).

Si algo existe y la relación de fundamentación está bien fundada, estas dos hipótesis llevan a contradicción. Cada ente existente es contingente por la primera hipótesis y, por la segunda, tiene un fundamento existente al que se vuelve a aplicar el mismo argumento. La inducción sobre una relación bien fundada descarta esa posibilidad. [Enunciado y prueba](../F_star_plus_v3_19.lean#L13021-L13030)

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

`hume_corpus_consistent` exhibe un modelo que satisface ambas hipótesis al admitir un regreso sin primer fundamento (`¬WF`). Ilustra la posibilidad que expone Cleantes en los *Diálogos sobre la religión natural* (IX, §§9.8–9.9). La atribución histórica y la consistencia de la reconstrucción formal son cuestiones distintas.

---

## 2. Los dos núcleos mínimos inconsistentes del naturalismo de barra libre (`§168`)

Cada fila describe un núcleo mínimo bajo la agrupación de hipótesis que muestra la tabla. Los núcleos son disjuntos como listas de piezas, aunque guardan una relación lógica: `STPrem` implica `STCont`. Si se elimina una pieza de un núcleo, el otro todavía puede bastar para obtener una contradicción.

| Núcleo | Piezas | Contradicción (`⊥`) | Minimalidad (quitar 1 pieza ⇒ modelo consistente) |
|---|---|---|---|
| **Núcleo 1 (Tenaza)** | `WF`, contingencia (`STCont ∧ ST st`), `LocalPSR` | `open_bar_core` (**0 axiomas**) | `core1_minimal`: sin `WF` → `M_Carroll_Local` (regreso); sin `LocalPSR` → `M_BruteWF` (hechos brutos); sin contingencia → `M_NecPhys` (lo físico necesario). Los tres modelos satisfacen además `nChance`, inducción (`pOrder`), `ZAB1` y `natExhausts`. |
| **Núcleo 2 (Inducción / portador)** | `InductiveReliability` (`k+2 ≤ n`), `natExhausts`, `A3`, `STPrem`, **PUENTE** `MeasureBorne` | `open_bar_second_core` (**sin elección**) | `core2_minimal`: sin **PUENTE** → Carroll + `pOrder`; sin inducción → Carroll + medida uniforme; sin `natExhausts` → `M_Anchor` (portador necesario no físico); sin `STPrem` → `M_Anchor` (estado inicial físico necesario de Oppy); sin `A3` → `M_SelfG` (autofundamentación). |

> **Honestidad explícita:** la rama sin `WF` (`open_bar_second_core`) depende del **PUENTE** `MeasureBorne`. Ninguna cita verificada del rival lo afirma, y Sean Carroll (*arXiv:1802.02231v2*, p. 14) lo niega expresamente.

---

## 3. Factura lado a lado (`§0.4`, `comparative_bill`)

| Eje | Compromiso del modelo naturalista | Factura del teísta `F*+` |
|---|---|---|
| **Selección de `w0`** | Selección bruta, o umbral arbitrario de unos `log N` bits (`threshold_naming_cost`, `pointing_cost`) | **Elección libre primitiva** que cuenta como explicación — **premisa, no teorema** (`tie_no_contrastive`) |
| **Fiabilidad inductiva** | Medida no invariante **sin portador** (Carroll p. 14, `carroll_reliability_price`), o negar la inducción, o negar el PUENTE (`papineau_survivor`) | Medida con portador, **solo vía el PUENTE `MeasureBorne`** |
| **Estructura modal** | `¬WF` (regreso), o hecho bruto individual (`¬LocalPSR`), o lo físico necesario (Spinoza: `spinoza_rowe_collapse`) | **Enlace indeterminista** (`theorem2a_no_necessitating_grounding`, `ground_power_not_chancy`): si la bondad determinara la elección, colapsaría igual (Rowe) |
| **Conocimiento del fundamento** | — | **Contingente**, relativo a mundo (`knowledge_is_contingent`); **sin simplicidad divina clásica** |
| **Complejidad** | Tabla o umbral de unos `log N` bits | **Complejidad baja del fundamento agencial (Dawkins): PREMISA**, no teorema (`zab_constant_no_pointing`) |
| **Valor / Mal** | `¬AsymDep` o `¬AsymDepBounded`: mal sin portador `(0, s)` o disvalor ilimitado por capacidad finita (`law_asymmetry_bounded`, Foot) | `AsymDep` **vía PUENTE axiológico declarado** |
| **Unicidad de la solución de existencia** | El sistema admite varias soluciones en los ejemplos de `pearl_unified` | `fix_unique` usa la buena fundación y la necesidad de las raíces. La unicidad del ser que satisface `Profile311` se demuestra por separado. |

---

## 4. Resultados clave adicionales (`§150–§167`)

- **Inducción (`§150–§152`):** bajo medida uniforme con `k + 2 ≤ n`, la inducción no es fiable (`uniform_no_induction`). Toda medida fiable es no invariante (`reliable_prefers_order`, con `LawSet dec k` fijado antes y con independencia de `p`). Con `A3` y `STPrem`, el trilema inductivo (`induction_trilemma`) fuerza: inducción no fiable, selector no invariante sin portador, o portador no físico y constructivamente necesario.
- **Asimetría acotada del valor (`§167`):** `law_asymmetry_bounded` (sin elección) generaliza `AsymDep` a toda razón finita `c` (`s ≤ c · g`), con mutantes explícitos (`bounded_mutant_bearerless`, `bounded_mutant_unbounded_c`). Negarla para todo `c` exige mal sin portador o disvalor ilimitado por capacidad finita.
- **Punto fijo (`§156`).** `pearl_unified` construye ejemplos con más de una solución de existencia en sistemas con ciclos, regresos, raíces contingentes o mal primario. `fix_unique` da condiciones suficientes para la unicidad de la solución.
- **Spinoza y Rowe (`§158`, `§161`):** `spinoza_rowe_collapse` (**0 axiomas**) muestra que el colapso modal golpea de forma **simétrica** tanto al determinismo impersonal como al agente determinado por la bondad.
- **Corpus citados (`§165–§166`):** Carroll (*arXiv:1802.02231v2* p. 14: asume el cuerno II, consistente), Papineau (*SEP* 2020: `papineau_retracts` condicional al PUENTE, `papineau_survivor` consistente sin el PUENTE), Foot (*Natural Goodness* 2001, verificada solo en fuentes secundarias concordantes: `foot_law_incompatible`), Oppy (`oppy_full_price`, `oppy_corpus_consistent`), Dasgupta (`dasgupta_is_A2` definicional, `dasgupta_survivor` vivo en el piso 2), Schmid, Bliss, Oberle y Pearce.

---

## 5. Precedentes, límites y lo que no se logró

- **Precedente directo en Lean 4:** **Alessio Montagner**, *"A Contingency Argument without the PSR"* (`doi:10.5281/zenodo.18253994`) y *"From Possibility to Divinity"* (`doi:10.5281/zenodo.20772373`), Zenodo 2026. `F*+` no reclama prioridad en la verificación mecánica de argumentos cosmológicos; su aporte es el mapa de premisas frente a costes con contramodelos/mutantes, estratificación `#print axioms` y factura bilateral. Precedente metodológico: Benzmüller y Woltzenlogel Paleo (*ECAI* 2014, `doi:10.3233/978-1-61499-419-0-93`).
- **Lo que sigue abierto y declarado sin adornos:** los contramodelos establecen la consistencia de las alternativas formalizadas; `MeasureBorne` y el puente axiológico siguen siendo **PUENTES**; las citas de Foot provienen de fuentes secundarias concordantes; el empate de verosimilitud sigue siendo irreducible; la preferencia de una medida por ciertas historias deja abierta la cuestión de la agencia intencional; la baja complejidad agencial (Dawkins) es premisa; la rigidez sin gemelos cualitativos (`MRig`) sigue siendo barata (y no se afirma medida cero, falsa en el análogo de Erdős–Rényi 1963).

El [resumen técnico](ABSTRACT_v3_19.md) detalla los contramodelos y la clasificación de las pruebas por dependencias. La [versión inglesa del repositorio](the_humean_pincer_en.md) contiene la bibliografía ampliada.
