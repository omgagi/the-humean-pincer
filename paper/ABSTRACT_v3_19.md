# The Humean Pincer: A Machine-Checked Map of the Exits from the Contingency Argument in Lean 4

*(título de trabajo; F*+ v3.19 — resumen en español)*

**Archivo:** `F_star_plus_v3_19.lean` (Lean 4.36.0 puro; sin Mathlib, sin `sorry`, sin axiomas propios, sin `open Classical` global). Es una copia de v3.18 a la que solo se le añadieron secciones (§165–§169). El único cambio en el texto heredado es la línea 2 de la cabecera, más el bloque de cabecera v3.19 insertado en ella. v3.18 y las versiones anteriores siguen intactas (sha256).
**Axiomas:** `F_star_plus_v3_19_axioms.txt` (944 líneas). Sus primeras 905 son idénticas byte a byte (`cmp`) a las de v3.18.
**Reconstrucción:** `v319work/build.sh`.

**Tesis del paper.** Lo que queda refutado es el **naturalismo de barra libre**, el que quiere todo a la vez (§168). Cada naturalismo consistente paga un cartel con nombre, y el teísmo de F*+ también paga el suyo (§0.4). No afirmo que falte una salida consistente: hay una para cada pieza (`core1_minimal`, `core2_minimal`).

## 0. Novedades de v3.19 (§165–§169)

### 0.1 Puentes anclados en el corpus del rival (§165–§166): columna "retracta: cita"

Cada cita se verificó el 2026-11-25 en la fuente indicada. La traducción formal de cada cita (PUENTE) es **nuestra**.

| Autor y cita verificada | Predicado de corpus | Teorema | Retracta / precio |
|---|---|---|---|
| **Carroll**, "Why Is There Something, Rather Than Nothing?", arXiv:1802.02231v2, p. 14 (paginación del PDF): *"as if the reliability of such laws implies the existence of a legislative body or a law-enforcement agency. It is precisely this kind of intuitive and metaphorical reasoning that we should be suspicious of"* | `CarrollReliabilityCorpus` = `CarrollCorpus` + `lawsReliable` (PUENTE: "reliability of such laws" ↦ `InductiveReliability`) | `carroll_no_total_bearer`, `carroll_reliability_price` (clásicos); `carroll_reliability_consistent` | **No retracta nada.** Carroll asume con sus propias palabras el cuerno (II): una medida fiable, no invariante (que prefiere el orden o es arbitraria) y **sin portador**. El cartel es "regularidades fiables sin legislador". Es consistente |
| **Papineau**, "Naturalism", *Stanford Encyclopedia of Philosophy* (1.ª ed. 2007; revisión sustantiva del 31-03-2020). Introducción: *"claims some kind of general authority for the scientific method"*. §1: *"the chances of those effects are fully fixed by prior physical circumstances"*; *"anything that makes a difference to the physical realm must itself be physical"* | `PapineauCorpus` (`sciAuthority`, `chanceFixed`, `physicalDifference`) | `papineau_retracts` (sin elección): corpus + A3 + STPrem + PUENTE `MeasureBorne` ⊢ ⊥ | Debe soltar **una** de estas: la autoridad del método científico (inducción), que lo que hace diferencia sea físico, STPrem o el PUENTE. `papineau_survivor`: su corpus es **consistente** negando el PUENTE |
| **Foot**, *Natural Goodness* (Clarendon, 2001), p. 5: *"I want to show moral evil as 'a kind of natural defect'"*; p. 27: *"moral defect is a form of natural defect"*; p. 33: *"The way an individual should be is determined by what is needed for development, self-maintenance, and reproduction"*. **Verificado solo en fuentes secundarias concordantes** (Armstrong, "Reading Philippa Foot's Natural Goodness"; Maverick Philosopher, 06-12-2016; reseña de Sadler, Pacific University), no en el texto primario | `FootCorpus` (`evilIsDefect`: todo mal factible es un defecto de una capacidad existente; PUENTE: defecto natural ↦ `FeasFun`) | `foot_law_incompatible` (sin elección), `foot_asymdep_denial_price` (clásico), `foot_consistent_mutant` | Con Foot, la **simetría de Law es falsa**. Negar AsymDep exige que algún nivel de bien sea **infactible sin mal** |

**PUENTES que siguen declarados:**
1. "Medida fiable no invariante ⇒ tiene portador que funda Cont" (`MeasureBorne`). Ningún texto verificado del rival lo afirma. Carroll lo **niega** expresamente (p. 14).
2. "Defecto natural ↦ capacidad frustrada; tener una capacidad es un bien". Foot lo respalda solo en paráfrasis secundaria.
3. "Autoridad del método científico ↦ fiabilidad inductiva bajo la medida objetiva".

No encontré una cita **verificable** de Oppy, Millikan o Railton que afirme la fiabilidad inductiva o el valor anclado en capacidades con cota. Por eso no los uso.

### 0.2 Asimetría acotada (§167)

`AsymDepBounded c Feas := (∀ g s, Feas g s → s ≤ c·g) ∧ ∀ g, Feas g 0`. AsymDep es el caso c = 1 (`asymdep_is_bounded_one`).

- `law_asymmetry_bounded` (sin elección), para todo c finito:
  - el bueno puede (g, 0) con g **arbitrario**;
  - el malvado **no** puede (0, s) con s > 0;
  - con bien acotado por G, el mal queda acotado por c·G;
  - no existe, para cada n, un factible con c·g + n ≤ s.
- `law_asymmetry_bounded_law`: con c = 1 retracta a Law.
- `foot_gives_bounded`: Foot da c = 1.
- **Mutantes.**
  - `bounded_mutant_bearerless`: si se permite Feas 0 s, no hay cota para **ningún** c y el mal gana sin límite con bien nulo.
  - `bounded_mutant_unbounded_c`: `FeasU` respeta "no hay mal sin portador", pero con g = 1 admite cualquier s. No es acotada para ningún c y la asimetría cae.
- **Consistencia:** `bounded_consistent` (FeasFun, para todo c ≥ 1).
- **Precio de negarla:**
  - `bounded_denial_price` (clásico): o un nivel factible con s > c·g (con g = 0, **mal sin portador**; con g > 0, exceso sobre la capacidad), o un bien infactible sin mal.
  - `unbounded_denial_price`: negarla para **todo** c manteniendo "bien sin mal" equivale a un **disvalor ilimitado por capacidad finita**.

### 0.3 El naturalismo de barra libre (§168)

`OpenBarNaturalism` reúne todas estas piezas: WF, contingencia (STCont ∧ ST st), STPrem, LocalPSR, A3, nChance, inducción fiable (k+2 ≤ n), ZAB1, natExhausts y el PUENTE `MeasureBorne` como pieza explícita. `open_bar_inconsistent` (0 ax.) prueba que esa conjunción es inconsistente.

**No afirmo minimalidad de la conjunción completa: es falsa, porque la Tenaza sola da ⊥.** Lo que se prueba es esto:

| Núcleo | Piezas | ⊥ | Minimalidad (quitar una pieza ⇒ modelo consistente) |
|---|---|---|---|
| **1 (Tenaza)** | WF, contingencia, LocalPSR | `open_bar_core` (0 ax.) | `core1_minimal`. Sin WF: Carroll (regreso). Sin LocalPSR: `M_BruteWF` (hechos brutos). Sin contingencia: `M_NecPhys` (lo físico es necesario). Los tres modelos cumplen **además** nChance, inducción, ZAB1 y natExhausts |
| **2 (inducción / portador)** | inducción fiable, natExhausts, A3, STPrem, PUENTE `MeasureBorne` | `open_bar_second_core` (sin elección) | `core2_minimal`. Sin PUENTE: Carroll + `pOrder`. Sin inducción: Carroll + medida uniforme. Sin natExhausts: `M_Anchor` con portador necesario **no** físico. Sin STPrem: `M_Anchor` con portador necesario **físico** (el estado inicial necesario de Oppy). Sin A3: `M_SelfG` (autofundamentación) |

- `open_bar_doubly_refuted`: sin WF sigue habiendo ⊥ por el Núcleo 2, y sin inducción sigue habiendo ⊥ por el Núcleo 1. **Honestidad:** la rama sin WF depende del PUENTE.
- `cores_independent`: los núcleos son **disjuntos** como conjuntos de piezas. El modelo de Carroll satisface a la vez Núcleo 1 − {WF} y Núcleo 2 − {PUENTE}. Relación declarada: STPrem ⊢ STCont (`st_implies_cont_derived`), así que la contingencia es un tema común, no una pieza común.
- **Redundancias declaradas:**
  - nChance y ZAB1 no figuran en ningún núcleo.
  - nChance no hace falta en el Núcleo 2, porque natExhausts basta.
  - STPrem, A3, natExhausts, la inducción y el PUENTE son redundantes para el Núcleo 1.

### 0.4 Factura lado a lado

| | Factura del ateo (naturalista consistente) | Factura del teísta F*+ |
|---|---|---|
| Selección de w0 | Selección bruta, o umbral arbitrario de unos log N bits (`threshold_naming_cost`, `pointing_cost`) | **Elección libre primitiva** que cuenta como explicación. Es premisa, no teorema (`tie_no_contrastive`) |
| Fiabilidad inductiva | Medida no invariante **sin portador** (Carroll p. 14, `carroll_reliability_price`), o negar la inducción, o negar el PUENTE (`papineau_survivor`) | Medida con portador, pero solo vía el PUENTE `MeasureBorne` |
| Modal | ¬WF (regreso), o hecho bruto individual (¬LocalPSR), o lo físico necesario (¬contingencia, Spinoza: `spinoza_rowe_collapse`) | **Enlace indeterminista** (teorema 2a, `ground_power_not_chancy`): si la bondad determinara la elección, colapsaría igual (Rowe) |
| Conocimiento del fundamento | — | **Contingente**, relativo a mundo (`knowledge_is_contingent`). No hay simplicidad divina |
| Complejidad | Tabla o umbral de unos log N bits | **Complejidad baja del fundamento agencial: PREMISA** (Dawkins), no teorema (`zab_constant_no_pointing`) |
| Valor | ¬AsymDep o ¬AsymDepBounded: mal sin portador o disvalor ilimitado por capacidad finita (Foot lo retracta) | AsymDep vía el PUENTE axiológico |
| Unicidad | Indeterminación del todo (`pearl_unified`) | La unicidad la da **nuestra** premisa Nec (`fix_unique`) |


## 1. Correcciones pedidas por el árbitro de v3.17 (heredado de v3.18)

- **(a)** `nonuniform_iff_functional` (§140) es una **tautología de umbral**: el V de `blind_propensity_trilemma` se define a partir de p. Lo reconozco y lo dejo demostrado (`functional_selection_threshold`). La corrección está en §151: V = legaliformidad (`LawSet dec k`), **fijada antes y con independencia de p**.
- **(b)** `dasgupta_concedes_ground` (§144) es **definicional**: `dasgupta_is_A2` prueba DasguptaRationalism ⇔ A2. El punto real de Dasgupta, un fundamento autónomo hecho de esencias impersonales, sigue vivo en el piso 2.
- **(c)** `label_naturalism_absorbs_theism` golpea a la **etiqueta**, no a Oppy completo. `oppy_full_price` (§154) trata al Oppy completo, que rechaza el perfil por la agencia y toma un estado inicial necesario. Su precio es ¬STPrem, más un estado inicial que no cumple **ningún** criterio físico y, si la inducción es fiable, una medida que prefiere el orden o es arbitraria. Sigue siendo consistente (`oppy_corpus_consistent`).

## 2. Inducción (§150–§152): el resultado central de v3.18

**Premisa declarada (PUENTE).** La fiabilidad, en el sentido externista de Goldman ("What Is Justified Belief?", 1979; reimpreso en *Reliabilism and Contemporary Epistemology*, OUP 2012, doi:10.1093/acprof:oso/9780199812875.003.0002), se mide con una **medida objetiva p sobre las 2^n historias** del modelo. La regla "proyecta la regularidad" acierta en las historias legaliformes, es decir, las describibles con menos de k+1 bits en un lenguaje fijo `dec`. Los teoremas valen **para todo `dec`**. El problema de Goodman (qué predicado es proyectable) no se resuelve aquí: se parametriza.

- `uniform_no_induction` (sin elección): con medida uniforme y k+2 ≤ n, **la inducción no es fiable**.
- `reliable_prefers_order` (sin elección) e `induction_selection_trichotomy` (clásico): una medida fiable no es invariante. Además:
  - o bien no distingue historias igualmente legaliformes, y entonces **pesa estrictamente más lo legaliforme** (selección por el orden como tal, con V independiente de p);
  - o bien contiene un **parámetro arbitrario** entre historias igualmente legaliformes.
- `induction_trilemma` (clásico), con A3 y STPrem: (I) la inducción no es fiable; (II) el selector no es invariante y **no tiene portador**; (III) tiene portador **no físico** y constructivamente necesario.
- `induction_needs_borne_selector`: para el naturalista de Oppy (`natExhausts`) el cuerno (III) está cerrado.
- Mutantes: `induction_mutants` (la medida sesgada al orden es fiable; la uniforme, no). Sobrevivientes consistentes: `induction_survivors`.
- **Tu quoque y límites.** El teísta también necesita una medida sesgada; la diferencia es el portador. Si el naturalista toma la inducción como **primitiva**, su precio es una **norma epistémica bruta**. Hume toma el cuerno escéptico (Enquiry §§4–5) y para él eso **no es vergonzoso**: es su tesis. El paso "medida objetiva = selección de la totalidad con portador" es un PUENTE, no un teorema.

## 3. Pinzas añadidas (§153–§161)

- **Punto fijo, al estilo de Pearl (§156).** `pearl_unified`: el ciclo cerrado A↔B, el regreso infinito sin fuente, el sistema bien fundado con raíz **contingente** y el mal primario (¬AsymDep) admiten **dos o más soluciones** de existencia. Solo WF con toda raíz **necesaria** da unicidad (`fix_unique`, `necessary_root_unique`). **La unicidad la da nuestra premisa de necesidad (Nec), no sale gratis.** La indeterminación no es una contradicción.
- **Solomonoff / MDL (§157).**
  - `pointing_cost`: en un lenguaje fijo, casi toda w0 solo se señala con una tabla de unos n bits.
  - `table_law_same_tie`: la tabla y la ley están en el **mismo empate** de verosimilitud que `tie_irreducible`.
  - `mdl_pincer`: sin prior de compresión no se puede preferir la ley a la tabla, lo que va contra la inducción científica. Con ese prior, la ley gana y la selección bruta de w0 queda penalizada.
  - Todo es **relativo al lenguaje** (hasta una constante, sin formalizar). **Dawkins:** que el fundamento agencial tenga complejidad baja o constante es **PREMISA**, no teorema.
- **Anti-Dawkins (§160).** `threshold_naming_cost`: nombrar N fronteras exige al menos N códigos, es decir, unos log N bits. `zab_constant_no_pointing`: el predicado ZAB tiene un código constante, **pero no señala w0**.
- **Spinoza y el espejo de Rowe (§158).**
  - `spinoza_rowe_collapse` (0 ax.): de □G y □(G→w0) se sigue □w0, lo que con un contingente da ⊥. Vale para el fundamento impersonal determinista **y** para el agente cuya elección está determinada por la bondad: **el precio es simétrico**.
  - `spinoza_pincer`: sin determinismo hay poder indeterminista, que lleva de vuelta a §139.
  - `nonnecessitating_reason_consistent`: de una razón no necesitante solo se prueba la **consistencia**, no su poder explicativo contrastivo.
- **Anti-Rowe y simetría residual (§161).**
  - `open_chain_no_best` y `tie_no_determination`: si el orden de valor no tiene máximo único, la bondad no determina w0 y el espejo de Rowe pierde su premisa.
  - `tie_breaks_equivariance`: ninguna regla determinista equivariante elige ante un empate, sea una ley impersonal o una elección. `tie_no_contrastive`: entre óptimos empatados no hay explicación contrastiva por valor.
- **Indiscernibles (§159).** `qualitative_twins_not_rigid`: dos individuos con el mismo perfil modal y leyes cualitativas dan una involución no trivial, así que el modelo no es rígido. `rigid_requires_haecceity`: un modelo rígido exige que las leyes distingan por identidad (**hecceidades primitivas**) o perfiles distintos.
  - `MRig` sobrevive porque sus individuos tienen perfiles distintos.
  - No intenté probar que los modelos rígidos sean de medida cero. Sería falso en el análogo de grafos: casi todo grafo finito grande es asimétrico (Erdős y Rényi, "Asymmetric graphs", *Acta Math. Acad. Sci. Hungar.* 14 (1963): 295–315, doi:10.1007/bf01895716).
- **AsymDep desde fuera (§153).** Se apoya en la teoría funcional del valor, la teleosemántica de Millikan (*Language, Thought, and Other Biological Categories*, MIT Press 1984, doi:10.7551/mitpress/4124.001.0001). Un mal es una función frustrada de un portador existente, y **tener una capacidad cuenta como un bien (PUENTE axiológico nuestro)**.
  - `functional_value_gives_asymdep`: de esa teoría se deriva AsymDep.
  - `asymdep_denial_needs_primary_evil`: negar AsymDep exige un mal primario sin función frustrada.
  - Mutante: `asym_functional_mutant`.

## 4. Factura comparada (`comparative_bill`)

- **Ateo:**
  - un umbral o frontera arbitraria, que cuesta unos log N bits;
  - una selección bruta de w0;
  - ante un empate, una ley determinista que o rompe la equivariancia (parámetro arbitrario) o colapsa (Spinoza).
- **Teísta:**
  - su elección rompe **igual** la simetría y tampoco tiene explicación contrastiva por valor;
  - solo la cubre la premisa explícita de que **la elección libre cuenta como explicación** (agencia libre primitiva);
  - si la bondad determinara la elección, colapsaría también (Rowe).
- **Honestidad:** el residuo tiene forma **simétrica**. La diferencia está en si se acepta la agencia libre como explicación, que es una premisa teísta, frente a una selección bruta.

## 5. Refugios: precio antes y después, con la columna "cartel" (qué tesis de su propio campo retracta)

| Refugio / salida | Precio v3.17 | Precio v3.18 (teorema) | Cartel: tesis propia que retracta | Estado | Retracta: cita (v3.19) |
|---|---|---|---|---|---|
| Empate (`tie_survivor`) | media | `induction_trilemma`, `induction_needs_borne_selector`, `mdl_pincer` | la fiabilidad de la inducción científica, o nChance (Papineau), o natExhausts | **sube a alta** para el naturalista metafísico, vía el PUENTE medida↔portador. El empate de **verosimilitud sigue siendo irreducible**. Consistente | Carroll 2018 p. 14 (cuerno II asumido); Papineau SEP 2020 (`papineau_retracts`, condicional al PUENTE) |
| Tercer cuerno de la propensión | tautología (a) | `reliable_prefers_order` | lo mismo que la fila anterior | corregido. **No probado:** que la selección sea agencia intencional | igual que la fila anterior |
| ¬AsymDep | barata | `functional_value_gives_asymdep`, `asymdep_denial_needs_primary_evil`, `primary_evil_indet` | la teleosemántica naturalista: exige un mal primario sin función | **sube a media**, vía PUENTE axiológico. En v3.19 se generaliza a c finito (`law_asymmetry_bounded`): negarla exige mal sin portador o disvalor ilimitado. Solo es más barata para quien niegue que una capacidad sea un bien | Foot 2001 pp. 5, 27, 33, en fuentes secundarias (`foot_law_incompatible`, `foot_asymdep_denial_price`, `bounded_denial_price`) |
| Regreso (Bliss/Hume) | media | `hume_no_total_bearer`, `regress_induction_price`, `regress_indet` | inducción fiable sin portador; el todo queda indeterminado | sube para el no humeano. **Hume acepta el escepticismo, que no le cuesta nada.** Consistente | Hume, *Enquiry* §§4–5 y 12.28 (ya en §118). Sin cita nueva |
| Actualismo ramificado | media | sin cambio (`branching_price`) | ¬WF + ¬recombinación causal | media; consistente | sin cita verificada del rival: PUENTE |
| Raíz contingente / WF | — | `pearl_unified` | ninguna lógica: indeterminación del todo | el mismo precio formal que el regreso. La unicidad depende de **nuestra** premisa Nec | Carroll 2018 p. 14 (contingencia); `open_bar_core` |
| Rigidez (`rigid_survivor`) | media vía PUENTE | `rigid_requires_haecceity` | hecceidades primitivas, si hay gemelos cualitativos | **sigue barata** sin gemelos cualitativos (MRig). Medida cero: **no** (Erdős–Rényi) | sin cita verificada: PUENTE |
| "Físico" como etiqueta | alta | sin cambio | el naturalismo deja de excluir al teísmo | alta, **solo contra la etiqueta (c)** | Oppy, ya en §118 |
| Oppy completo | — | `oppy_full_price` | estado inicial necesario sin ningún criterio físico; medida que prefiere el orden o arbitraria | **media-alta**; consistente | Oppy, "'Uncaused Beginnings' Revisited" (OPPUBR), ya en §154; `core2_minimal` (sin STPrem) |
| Dasgupta | "concede" | `dasgupta_is_A2` | ninguna: sube al piso 2 | **definicional (b)** | Dasgupta 2016, ya en §137 |
| Spinoza (impersonal determinista) | — | `spinoza_rowe_collapse` | la contingencia del universo (Carroll p. 14, Hume 12.28) | alta para el necesitarista. **Simétrico** para el teísta determinado por la bondad | Carroll 2018 p. 14; Hume 12.28 |

**Qué sigue barato (marcado):**
1. El empate de **verosimilitud**, que es irreducible.
2. La rigidez sin gemelos cualitativos.
3. ¬AsymDep, **solo** para quien niegue que tener una capacidad sea un bien. Ya no lo es para quien acepte capacidades y pondere su frustración: con cualquier c finito (`law_asymmetry_bounded`) negarla exige mal sin portador o disvalor ilimitado.
4. Para Hume, el cuerno escéptico, que es su propia tesis.
5. El residuo de la elección ante un empate, que es simétrico entre ateo y teísta.

## 6. Estado del arte (solo fuentes verificadas)

- **Montagner (precedente directo).**
  - A. Montagner, "A Contingency Argument without the PSR", Zenodo, 2026, doi:10.5281/zenodo.18253994. Usa Lean 4, Prover9 y Mace4.
  - A. Montagner, "From Possibility to Divinity: A Machine-Checked PSR-Free Cosmological Argument", Zenodo, 2026, doi:10.5281/zenodo.20772373. Usa Lean 4.29.1, Vampire y Z3. Deriva una entidad necesaria idéntica a su contenido mental y justifica la premisa de posibilidad con un combinatorialismo de tipo Armstrong.
  - **Este trabajo es anterior a F*+ en lo esencial: un argumento cosmológico verificado en Lean 4.** La diferencia está en el diseño. Montagner prescinde del PSR y usa axiomas de primer orden. F*+ trabaja con modelos de Kripke con fundamentación y PSR local, y mantiene un registro de premisas con contramodelos y mutantes para cada una, una clasificación `#print axioms` (0 / sin elección / clásico) y una hoja de renuncias con precio. F*+ no reclama prioridad en la verificación mecánica de argumentos cosmológicos.
- **Benzmüller y Woltzenlogel Paleo**, "Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated Theorem Provers", ECAI 2014, pp. 93–98, doi:10.3233/978-1-61499-419-0-93. Es el antecedente metodológico de la teología computacional. En trabajos posteriores, los mismos autores detectaron la inconsistencia de los axiomas originales de Gödel.
- **Koons y Pruss**, "Skepticism and the principle of sufficient reason", *Philosophical Studies* 178(4): 1079–1099 (2020), doi:10.1007/s11098-020-01482-3. Sostienen que negar el PSR para hechos naturales básicos lleva al escepticismo empírico. Corresponde a §97/§112 de F*+.
- **Rasmussen**, "A New Argument for a Necessary Being", *Australasian Journal of Philosophy* 89: 351–356 (2011), doi:10.1080/00048402.2010.523706. Pruss y Rasmussen, *Necessary Existence*, OUP 2018, doi:10.1093/oso/9780198746898.001.0001.
- **Schmid**:
  - "The fruitful death of modal collapse arguments", *IJPR* 91(1): 3–22 (2021/22), doi:10.1007/s11153-021-09804-z.
  - "From Modal Collapse to Providential Collapse", *Philosophia* 50(3): 1413–1435 (2022), doi:10.1007/s11406-021-00438-z.
  - Schmid y Mullins, "The aloneness argument against classical theism", *Religious Studies* 58(2): 401–419 (2022), doi:10.1017/S0034412520000554.
  - Schmid y Malpass, "Branching actualism and cosmological arguments", *Philosophical Studies* 180(7): 1951–1973 (2023), doi:10.1007/s11098-023-01958-y.
- **Pearce**:
  - "Foundational Grounding and the Argument from Contingency", *Oxford Studies in Philosophy of Religion* 8 (2017), doi:10.1093/oso/9780198806967.003.0011.
  - "Foundational Grounding and Creaturely Freedom", *Mind* 131(524): 1108–1130 (2022), doi:10.1093/mind/fzab024.
  - "Metaphysical Rationalism Requires Grounding Indeterminism", *JAPA* 11(2): 303–322 (2025), doi:10.1017/apa.2024.17.
- **Bliss**, "Viciousness and the structure of reality", *Philosophical Studies* 166(2): 399–418 (2013), doi:10.1007/s11098-012-0043-0.
- **Dasgupta**, "Metaphysical Rationalism", *Noûs* 50(2): 379–418 (2016), doi:10.1111/nous.12082.

## 7. Críticos y su precio en F*+ (§137, `state_of_art_sheet`)

| Autor / objeción verificada | Respuesta en F*+ | Precio o estado |
|---|---|---|
| Sobel, vía Benzmüller–Woltzenlogel Paleo: colapso modal | `theorem2a_no_necessitating_grounding`: en F*+ el fundamento no necesita | F*+ paga con un enlace indeterminista |
| Schmid 2021: el colapso modal se evita si y solo si el enlace es indeterminista | `ground_power_not_chancy` y el teorema 2a | **concedido**: F*+ está en el cuerno indeterminista |
| Schmid 2022: colapso providencial | `selection_not_knowledge`: la base de selección no da conocimiento; PK2 es **premisa** | **concedido**: PK2 sigue siendo premisa (semibarata) |
| Schmid y Mullins 2022: argumento de la soledad (simplicidad + omnisciencia + libertad) | `knowledge_is_contingent` (0 ax.): en F*+ el conocimiento del fundamento es relativo a mundo y contingente | F*+ **no asume simplicidad divina**, así que la objeción no lo alcanza. Lo que concluye no es el teísmo clásico |
| Schmid y Malpass 2023: actualismo ramificado contra Rasmussen / Grim Reaper | `patchwork_gives_wf`; desde v3.17, `branching_alone_insufficient` y `branching_price` | **ya no es barato**: negar Patchwork no basta, porque el corpus de Carroll o de Hume con WF es inconsistente; hay que pagar ¬WF + ¬recombinación causal (precio medio, o medio-alto para el humeano). Sigue siendo consistente |
| Bliss 2013: el regreso infinito no es necesariamente vicioso | `hume_corpus_consistent`, `srcreg_mutant`, `no_source_regress` | **concedido**: el regreso es consistente; su precio es la dependencia sin donante, que es un coste y no una contradicción |
| Koons–Pruss 2020 frente a la réplica neohumeana (las leyes como regularidades garantizan fiabilidad en mundos cercanos) | `restriction_breaks_parity`, `externist_mutant` | el neohumeano recupera Safety restringiendo la cercanía; F*+ muestra que eso rompe la paridad, pero es una salida consistente |
| Dasgupta 2016: hechos autónomos no aptos para fundamento | `dasgupta_contingent_autonomy_price`, `dasgupta_necessary_autonomy_ok`; desde v3.17, `dasgupta_concedes_ground` | si la autonomía se limita a lo necesario, **concede A2 y un fundamento necesario**, y la disputa sube a los pisos 2–4. **Declaración:** `dasgupta_concedes_ground` es **definicional** (`dasgupta_is_A2`: DasguptaRationalism ⇔ A2). El punto real de Dasgupta, un fundamento de esencias impersonales, sigue vivo en el piso 2 (`dasgupta_survivor`) |
| Oberle, "Metaphysical Foundationalism and the PSR", *Dialogue* 2022, doi:10.1017/s001221732200018x: el PSR es compatible con el fundacionalismo si el fundamento no es un orden parcial estricto | `self_ground_collapse` (precio de ¬A3) | consistente; su precio es el colapso explicativo por autofundamentación |
| Pearce 2025: el racionalismo metafísico exige indeterminismo de fundamentación | teorema 2a, `ground_power_not_chancy` | **convergencia** más que objeción |
| Montagner | no se encontró ningún crítico publicado verificado | **fuera de alcance** |
| Pearce 2017 (crítico específico) | no se encontró ninguna objeción concreta verificada | **fuera de alcance** |

## 8. Justificación filosófica de las premisas (revisada letra a letra contra el código)

- **AsymDep** (§113). En el código: `AsymDep Feas := (∀ g s, Feas g s → s ≤ g) ∧ ∀ g, Feas g 0`. Ninguna combinación factible tiene más mal que bien, y todo bien es factible sin mal. La sostiene la tradición privativa, por ejemplo Anglin y Goetz, "Evil is Privation", *IJPR* 13 (1982): 3–12, doi:10.1007/bf00148934. Es una **premisa negable**: negarla es consistente (`law_mut_no_asym`), y `asym_price` muestra lo que acepta quien la niega. `asymdep_still_cheap` (v3.16) quedó **superado**. Desde v3.18 el precio es **medio**: con la teoría funcional del valor, `functional_value_gives_asymdep` la deriva y `asymdep_denial_needs_primary_evil` exige un mal primario sin función frustrada. Desde v3.19 se **generaliza** con `AsymDepBounded c` y `law_asymmetry_bounded`, para todo c finito, así que ya no depende del techo 1:1. Negarla (`bounded_denial_price`, `unbounded_denial_price`) obliga a aceptar **mal sin portador** (0, s) con s > 0, o un **disvalor ilimitado por capacidad finita**. Queda negable a precio menor solo si se niega que tener una capacidad sea un bien (PUENTE axiológico).
- **STPrem** (§47, apoyada en §34). En el código: `STPrem M w0 ST st := STDependsOn M w0 ST st ∧ M.Cont w0 st`, donde `STDependsOn M w0 ST st := ∀ x, ST w0 x → M.E w0 x ∧ ∀ v, M.E v x → M.E v st`. Dice que todo lo físico existe en w0 y depende existencialmente de la variedad `st` (no existe en ningún mundo sin `st`), y que `st` es contingente. De ahí se deriva que todo lo físico es contingente (`st_implies_cont_derived`).
  - El dilema de Hempel ("Comments on Goodman's *Ways of Worldmaking*", *Synthese* 45 (1980): 193–199, doi:10.1007/bf00413558) **respalda el paso de criterios físicos reales (`PhysCrit`, §128) a la contingencia de lo físico**. `oppy_physical_vacuous` muestra que un ser necesario no cumple ningún `PhysCrit`. `hempel_dilemma` muestra que, para cualquier etiqueta "físico", o todo lo físico existente es contingente, o la etiqueta la lleva un ser necesario indiscernible, por criterios físicos, del fundamento clásico.
  - Hempel no respalda la parte de dependencia de `st` (`STDependsOn`). Esa parte es premisa nuestra (PUENTE con la física de la variedad espaciotemporal).
- **Safety** (§112). En el código: `SafeBelief M w0 Close d o := ∀ v, M.R w0 v → Close v → M.E v d → M.E v o`. En todo mundo accesible y cercano donde está el dato `d`, está también el objeto `o`. Fuentes: Sosa, "How to Defeat Opposition to Moore", *Noûs* 33 (1999): 141–153, doi:10.1111/0029-4624.33.s13.7, y Williamson, *Knowledge and its Limits*, OUP 2000. La premisa negable que la conecta con la brutalidad es `ModalBruteParity` (simetría de Koons–Pruss 2020, §4). Negarla tiene su precio: `restriction_breaks_parity`, `externist_mutant`.
- **WF** (§110). En el código: `WellFounded (inducedSG M w0)`, donde `inducedSG M w0 x y := ∃ X Y, M.G w0 X Y ∧ X x ∧ Y y`: la relación "x figura en un fundamento de algo que contiene a y" no admite cadenas descendentes infinitas. Schaffer, "Monism: The Priority of the Whole", *Philosophical Review* 119 (2010): 31–76, doi:10.1215/00318108-2009-025, la asume. Cameron, "Turtles All the Way Down", *Philosophical Quarterly* 58 (2008), doi:10.1111/j.1467-9213.2007.509.x, la considera defendible pero no lógicamente obligatoria. Bliss (2013) la discute. En F*+ es una premisa con precio: regreso sin donante, `hume_no_donor`.
- **ZABMin** (§124). En el código hay dos conjuntos:
  - **(i) estabilidad modal diagonal de los seres a se:** todo `x` con `NecExConstructive w0 x` existe en todo mundo `v` alcanzable desde w0 por cadenas finitas de `R` (`Reach M n w0 v`);
  - **(ii) existencia y unicidad del fundamento en w0:** para todo ser a se `x` y toda pluralidad contingente no vacía `Y` en w0, existe un fundamento de `Y`, y todo fundamento de `Y` es exactamente `{x}`.
  - **No debe confundirse con `PluralZAB` (§104)**, que es la premisa de "ningún corte en la jerarquía de inclusión entre una pluralidad contingente y su extensión" para una exigencia `Req`. La lectura Erlangen de las fronteras arbitrarias (Klein, 1872; §111) es la motivación de la familia ZAB, no el contenido de ZABMin.
- **LocalPSR** (§89). En el código: `LocalPSR M w0 ST := ∀ y, ST w0 y → M.Cont w0 y → ∃ X, M.G w0 X (fun z => z = y) ∧ ∃ x, X x ∧ ST w0 x`. Todo individuo físico contingente tiene un fundamento singular que incluye algo físico: es la explicación científica local. Pruss, *The Principle of Sufficient Reason: A Reassessment*, CUP 2006, doi:10.1017/cbo9780511498992. Su negación por exención individual es consistente (`exemption_double_break`), y en v3.17 se encarece en modelos no rígidos (`rigidifier_not_definable`).

## 9. Clases de axiomas de lo nuevo

**v3.19 (§165–§168).** Hay 39 teoremas nuevos:
- **12 constructivos**, sin axiomas. Entre ellos `open_bar_inconsistent` y `open_bar_core`.
- **16 sin elección**, que usan solo propext o Quot.sound. Entre ellos `law_asymmetry_bounded`, `papineau_retracts`, `open_bar_second_core`, `open_bar_doubly_refuted` y `foot_law_incompatible`.
- **11 clásicos.** Entre ellos `carroll_reliability_price`, `bounded_denial_price` y `core2_minimal`.

La tabla completa está en §169 y en `_axioms.txt`.

**v3.18 (§150–§163).** 60 teoremas: 19 constructivos, 23 sin elección y 18 clásicos (tabla en §164).

## 10. Lo que no se logró

- **v3.19:**
  - El PUENTE `MeasureBorne` sigue siendo PUENTE. Ningún rival verificado lo afirma, y Carroll lo niega (p. 14).
  - La refutación sin WF depende de ese PUENTE.
  - La cita de Foot está verificada solo en fuentes secundarias.
  - No hallé citas verificables de Oppy, Millikan o Railton para los dos puentes.
  - nChance y ZAB1 resultan redundantes para ambos núcleos.
  - La minimalidad de la conjunción completa es falsa y no se afirma.
- El empate de verosimilitud **no se rompe**.
- El vínculo "medida objetiva = selección con portador" es un **PUENTE**, no un teorema.
- No se demostró la agencia intencional de la selección.
- La complejidad baja del fundamento agencial (Dawkins) es **premisa**.
- La explicación contrastiva de una razón no necesitante **no** se formaliza; solo su consistencia.
- La medida cero de la rigidez **no** se logra (y probablemente es falsa).
- AsymDep depende de un PUENTE axiológico.
- La invariancia de Kolmogorov entre lenguajes no está formalizada.
- Toda renuncia sigue siendo consistente: **ninguna salida está cerrada**, y no afirmo que falte una salida consistente. El ateo no queda obligado a nada vergonzoso por pura lógica. Lo que queda demostrado es qué tesis de su propio campo tiene que soltar en cada salida, y dónde esa factura es simétrica con la del teísta.
