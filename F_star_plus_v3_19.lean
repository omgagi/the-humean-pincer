-- ============================================================
-- F*+ v3.19 (extiende v3.18; v3.7–v3.18 quedan congelados en sus archivos)
-- Lean 4 puro | Sin Mathlib | Sin imports | Sin sorry / axiom propio
-- Sin `open Classical` global (uso clásico sólo puntual, ver tabla final)
--
-- Lo que este archivo afirma (todo demostrado abajo):
--  * Núcleo A1–A3 sobre un marco de Kripke ARBITRARIO.
--    `frame_characterization`: un marco (W,R,w0) admite un modelo del
--    núcleo  ⇔  ∃ v, R w0 v ∧ v ≠ w0.  Ninguna otra condición sobre R.
--    `core_imposes_no_frame_condition`: modelo del núcleo con R no
--    reflexiva, no simétrica y no serial; `indep_S4`: con R no transitiva.
--  * Consistencia: `core_consistent`, `all_layers_consistent`
--    (núcleo + S4 + Univ + Irredundant + Asym + MereoDep + NoCGN + NoBrute).
--  * Independencia de A1, A2, A3 y de CADA capa opcional
--    (+S4, +Univ, +Irredundant, +Asym, +MereoDep, +NoCGN, +NoBrute):
--    `independence_summary`.
--  * Qué es constructivo y qué clásico: tabla `#print axioms` al final.
--
-- v3.6 (§50–§53): objeciones publicadas y discriminación teísmo/naturalismo.
--  §50 `routeC` (Corte + UniqueGM ⇒ miembro necesario no causado, sin WF,
--   sin NoBrute, sin GDG); `uniqueGM_of_noBrute`; `cut_alone_insufficient`
--   (MC2: núcleo + Corte, sin UniqueGM ni CFweak ⇒ falla).
--  §51 `oppy_model` (estado inicial necesario NATURAL: sólo viola STPrem);
--   `oppy_must_be_indeterministic` (estado inicial determinista ⊥ núcleo).
--  §52 `ground_profile`: único, fundamento único de Cont, no causado,
--   no ST, no necesitante, poder indeterminista. Agencia NO se deriva.
--  §53 `vanInwagen_escape`: la gran conjunción contingente está explicada
--   por un fundamento externo que no la necesita (precio: no contrastiva).
--  Literatura: LITERATURE_v3_6.md.
-- v3.7 (§55–§60): flanqueo.
--  §55 STPrem desde premisas naturalistas: composición ⇒ acoplamiento ⇒
--   "fija un hecho contingente" ⇔ contingencia (`fixes_iff_cont`, 0 axiomas);
--   dictum de Hume en s; `stprem_from_naturalism`; precio de Oppy:
--   `necessary_state_thin`, `oppy_price`, `oppy_thin_model`;
--   `naturalism_consistent_with_ground`.
--  §56 Dilema Dana–Schmid: `bulbs_loop_inconsistent` (finito),
--   `causal_loop_excluded`, `dana_schmid_dilemma` (patchwork restringido a
--   arreglos bien fundados es consistente con pasado infinito), `koons_patch_no_inf_past`.
--  §57 Della Rocca: `della_rocca_no_distinctions` (0 axiomas), `della_rocca_vs_core`,
--   `fstar_psr_restricted_escape`.
--  §58 p-morfismos que preservan G: `PMor.core_iff`, `pmor_transfer_ground`.
--  §59 Agencia: `agency_from_dichotomy` + 2 contramodelos;
--   `oppy_satisfies_agency_premises`.
--  §60 `encierro_v37`, `encierro_v37_naturalist`, `encierro_v37_disjunctive`,
--   `mutant_kill_table_v37` (5 filas completas).
--  §62–§65 Fuente única modal e infinitud (iteradas):
--   `source_over_all_impossible` (variante máxima imposible, 0 ax.);
--   `source_plural_constructive`, `sourcePart_constructive` (0 ax.);
--   `soleSource_derived` (núcleo + UniqueGM + DistDown, R arbitraria);
--   `sourcePart_denial_cost`; `modalSourcePart_derived` (+ NecNec); Clarke: `Unlimited`,
--   `unlimited_of_absNec` (0 ax.), `unlimited_of_trans`; Aquino:
--   `nec_depends_only_on_nec` (0 ax.); maestro `unlimited_soleSource_ground`;
--   mutantes `source_mutant_table` (A1, A2, A3, UniqueGM, DistDown, transitividad);
--   invariancia `pmor_sourcePart`, `pmor_unlimited`.
--  v3.8 (§67–§73): conjunto primitivo mínimo y TEOREMA DEL PRIMER FUNDAMENTO.
--   §67 nueve primitivos P1–P9 (`Primitives`): A3, A2, STPrem, GDG, NoBrute,
--       DistDownCont, ClarkeR, Dichotomy, ChanceNeedsST. Fusiones: Diag+Herencia
--       → A2; A1 eliminada; DistDown → DistDownCont (más débil, y EQUIVALENTE a la
--       fuente única: `distDownCont_iff_soleSource`); Clarke global / TransR →
--       ClarkeR (más débil que ambas, EQUIVALENTE a la ilimitación:
--       `stableFrom_iff_unlimited`, 0 axiomas).
--   §68 `first_ground_theorem` (∃! u: necesario, necesariamente necesario,
--       ilimitado, no causado, no ST, fundamento último único de todo lo
--       contingente, fuente única (SoleSource) de lo contingente actual, Aquino-infinito,
--       no necesitante, poder indeterminista agencial). `first_ground_theorem_dn`:
--       0 axiomas con las formas constructivas de P5/P7 (clásicamente equivalentes).
--       Variantes `_v37` y `_naturalist`.
--   §69 costes de negación por primitivo y `first_ground_disjunctive` (lista de precios).
--   §70 `first_ground_premises_consistent` (modelo no trivial con los 9 primitivos).
--   §71 `fg_mutant_table`: un contramodelo por primitivo (los otros 8 valen).
--   §72 `PMorS`: invariancia con mapa de dominio sólo SOBREYECTIVO (existencia del
--       fundamento se transfiere); `m3dup_breaks_uniqueness`: la unicidad NO es
--       invariante bajo morfismos no inyectivos.
--  Lo demostrado es la LÓGICA (premisas ⇒ conclusión, independencia, consistencia,
--  costes). Los nueve primitivos son premisas sustantivas negables, cada una con precio.
--  v3.9 (§74–§80): CRÍTICA INTERNA del naturalismo.
--   §74 `NaturalistCommitments` (5 compromisos explícitos: A3, dependencia de lo
--       físico respecto de st, contingencia de lo físico, GDG, azar con portador
--       físico). A2 NO está incluido: Carroll y Oppy lo niegan explícitamente.
--   §75 `atheist_self_contradiction` (clásico) y `_dn` (0 axiomas): compromisos
--       + A2 + negar el fundamento necesario no físico ⊢ ⊥. `atheist_full_contradiction`
--       para el perfil completo de v3.8 (exige además P5–P8, no naturalistas).
--   §76 `naturalist_closure_inconsistent` (0 axiomas): compromisos + cierre causal
--       de lo físico (Papineau) + A2 + algo físico ⊢ ⊥.
--   §77 no vacuidad: `naturalist_commitments_consistent`; y
--       `naturalist_brute_fact_consistent`: SIN A2 los compromisos (incluido el
--       cierre causal) son consistentes con la NEGACIÓN del fundamento.
--   §78 `nat_mutant_table`: cada compromiso y A2 son necesarios.
--   §79 `nat_outside_table`: NoBrute, DistDownCont, ClarkeR, Dicotomía no se
--       derivan de los compromisos ni con A2.
--  Resultado honesto: el ateo NO se contradice por sus compromisos solos; se
--  contradice si además acepta A2. Su salida consistente es el hecho bruto.
--  v3.10 (§81–§88): CINCO PISOS, con etiquetas honestas.
--   Renombre: el antiguo `Omnipotent` (sólo "fuente única de lo contingente
--       ACTUAL") pasa a `SoleSource` (OmniPart→SourcePart, ModalOmni→ModalSourcePart,
--       omni_*→source_*). `Omnipotent` queda para la noción contrafáctica.
--   §81 piso 2: `Omnipotent` (todo estado POSIBLE en el poder de u), premisa
--       puente `ModalPlenitude`; `power_floor` (0 ax.), `omnipotent_needs_modal_A2`
--       (0 ax.); contramodelos McEar (marco pobre) y Demiurgo (tope N).
--   §82 piso 3: `Omniscient` sobre K : W → D → (W → Prop) → Prop (estratificado, sin
--       reificar proposiciones en D); premisa `PracticalKnowledge`;
--       `grim_no_set_of_all_truths` (Cantor) muestra qué NO se afirma.
--   §83 piso 4: `PerfectlyGood`; premisa axiológica EXPLÍCITA `RationalNoDefect`
--       (negable; `Bad` es parámetro, no definido).
--   §84 `supreme_profile_theorem_dn` (0 ax.), `supreme_profile_theorem`,
--       `encierro_v310` (12 precios).
--   §85 consistencia conjunta y contramodelos: Creador ciego, Dios malvado (Law),
--       indiferente; `grim_does_not_apply`.
--   §86 refuerzo del piso 2 (bloque de referencia t3400u, verificado): `omnipotent_iff_modal`,
--       `MaximalPower`, `stone_paradox_blocked`, `PowerCap`/`NoCap`, P11
--       `LimitRequiresExternalDep` (Escoto–Rasmussen), `first_ground40_theorem(_dn)`,
--       `first_ground40_disjunctive` (11 precios), `atheist_full40_contradiction`
--       (NO es crítica interna), modelo infinito `MInfGround`, mutantes de P10 y P11,
--       `nat_outside_P10_P11`.
--   §87 `supreme_mutant_table`: 12 filas, una por premisa del teorema maestro.
--   §88 tabla `#print axioms`.
--  Todo es CONDICIONAL: premisas ⇒ perfil. Cada premisa no lógica es negable y
--  tiene un precio explícito y un contramodelo compilado.
--  v3.11 (§89–§96): respuesta a las críticas t3406u/t3408u.
--   §89 naturalismo científico real: `LocalPSR`, `NaturalistCommitmentsSci`;
--       `carroll_local_consistent`: explicación física local completa + cierre
--       causal + PSR finito SIN A2 ni ser necesario (G no vacío). La salida de hecho
--       bruto SIGUE ABIERTA; su precio exacto: negar la agregación infinita
--       (`sci_brute_price`) con infinitos contingentes (`sci_finite_forces_ground`).
--   §90 `lawlike_count`, `lawlike_fraction` (conteo exacto en Nat); la improbabilidad
--       exige medida uniforme (negable) y el tu quoque (theorem2a/2b) obliga a comparar
--       en igualdad de condiciones: `equal_footing`, `selector_breaks_tie` (Nat × Nat,
--       priors y verosimilitudes como parámetros).
--   §91 `ZeroArbitraryBoundary` (UNA condición de homogeneidad de etapas y seres a se):
--       deriva P7 (`zab_clarke`), P5 (`zab_uniqueNec`, `zab_noBrute`), P6
--       (`zab_distDown_at`) y P10 (`zab_plenitude`, con lo fundado no vacío).
--       NO deriva P11 (`zab_not_P11`); es ESTRICTAMENTE más fuerte que P5∧P7∧P10
--       (`mzab_separation`).
--   §92 piso 3: `old_canBring_trivial` (la definición vieja era trivial);
--       `BringsAbout` (control contrafáctico real, excluye necesarias), `OmniscientC`
--       (restringida a verdades contingentes fijadas por contingentes), premisa
--       `PracticalKnowledge2`; `SelectionBasis` = base informacional mínima de
--       selección (NO mente ni omnisciencia), `selection_not_knowledge`.
--   §93 piso 4: `PrivativeTheory` (negable), `law_symmetry_broken`,
--       `maximally_evil_contradicts_aseity`; mutante `law_mirror_consistent`: sin
--       teoría privativa (con la teoría espejo) el creador malvado vuelve a compilar.
--   §94 `supreme311_theorem` (10 premisas), `encierro_v311` (10 precios).
--   §95 `supreme311_consistent` (valores no triviales) y `supreme311_mutant_table`.
--   §96 tabla `#print axioms`.
--  v3.12 (§97–§103): ficha de abismos (Ivan t3409u/t3410u). Cada salida que queda
--  tiene una caída probada; el salto sigue siendo LÓGICAMENTE posible y cada premisa
--  de paridad es negable, con precio explícito.
--   §97 abismo 1 (hecho bruto): `Warranted` (garantía internalista, negable),
--       `BrutenessParity` (paridad, negable), `Veridical`;
--       `brute_fact_skeptical_collapse`, `carroll_self_undermining` (0 axiomas).
--       Salidas: `carroll_restricted_escape` (negar paridad: frontera explícita
--       finito/totalidad, `CostParity`), `veridical_needed`, `externalist_escape`.
--   §98 abismo 2 (Oppy): `oppy_physical_necessary_impossible`, `oppy_concedes_ground`
--       (sin Dicotomía: fundamento único con todo el perfil de pisos 0–1 salvo
--       agencia), `oppy_no_fix_falls` (no fijar nada contingente ⇒ ¬A2 ⇒ abismo 1).
--   §99 abismo 3 (autofundamentación): `self_ground_collapse`; salida `selftot_escape`.
--   §100 abismo 4 (negar privatio): `evil_argument_needs_asymmetry`.
--   §101 `abyss_theorem` (disyunción maestra) y `abyss_sheet` (ficha).
--   §102 `abyss_consistent` y mutantes `abyss_mut_*`.
--   §103 tabla `#print axioms`.
--  v3.13 (§104–§109): el vínculo CostParity–ZAB deja de ser analogía (Ivan t3411u).
--   §104 `PluralZAB` / `PluralZABG` (ZAB sobre pluralidades: ningún corte entre Y y su
--        extensión; PREMISAS NUEVAS). `parity_iff_pluralZAB` (0 ax.): la paridad de §97
--        ES la ZAB-pluralidades. `carroll_cost_eq_zab`: CostParity ⇔ ¬PluralZAB ⇔
--        frontera de inclusión (⇒ con 0 ax., ⇐ clásica).
--   §105 `carroll_boundary_is_arbitrary` (corte {0} ⊆ totalidad, sin etapa finita que
--        lo marque; la ZAB modal no lo ve), `carroll_escape_violates_zab` (0 ax.).
--   §106 relación con la ZAB modal: ZAB ∧ ∃ ser a se ⇒ PluralZABG; la ZAB modal sola
--        NO la implica (Carroll) ni es implicada por ella (MMcEar): independientes.
--   §107 `abyss_theorem_v313`, `abyss_sheet_v313`; §108 consistencia y mutantes;
--   §109 tabla `#print axioms`.
--  v3.14 (§110–§117): tenaza, Erlangen, externismo, Law asimétrico, testigo infinito
--  (Ivan t3412u/t3413u).
--   §110 TENAZA: `tenaza_constructive` (WF + PSR individual ⇒ ¬¬∃ necesario; 0 ax.),
--        `tenaza` (necesario NO físico), `tenaza_naturalist` (WF + LocalPSR física +
--        contingencia de lo físico + un físico ⇒ ⊥; 0 ax., sin A2/J_agg/paridad/A3),
--        `carroll_local_not_wellfounded`, `carroll_two_abysses` (¬WF y violar Patchwork
--        causal, o un individuo físico sin explicación local). WF es premisa NEGABLE.
--   §111 ZAB como invariancia por automorfismos: `Aut`, `InvD`, `DFml` (lo definible es
--        invariante), fronteras arbitrarias (exención de st, dos necesarios, McEar,
--        tope del Demiurgo); rigidez (`rigid_all_invariant`); la invariancia NO
--        implica PluralZAB (`invariance_not_pluralZAB`).
--   §112 externismo: `SafeBelief`, `externist_collapse`, mutante `externist_mutant`.
--   §113 Law con dependencia asimétrica (Nat × Nat): `law_asymmetry`.
--   §114 `supreme314_theorem` (+P11 ⇒ sin tope), `supreme314_consistent` en MInfGround.
--   §115 `abyss_theorem_v314`, `abyss_sheet_v314`; §116 consistencia y mutantes;
--   §117 tabla `#print axioms`.
--  v3.15 (§118–§127): corpus citado y retractaciones (Ivan t3416u…t3419u).
--   §118 `CarrollCorpus` (Carroll 2018, arXiv:1802.02231, pp. 3/14/16): la salida
--        teísta retracta `noNecessary`; con WF la tenaza fuerza retractar LocalPSR o
--        la contingencia de lo físico; el corpus es CONSISTENTE pagando ¬WF.
--   §119 `HumeCorpus` (Enquiry 12.28; Dialogues IX 9.5; carta a J. Stewart 1754).
--        Hume NO fue ateo declarado. `hume_wf_retracts` (0 ax.): sus dos tesis + WF ⇒ ⊥;
--        su salida es la de Cleanthes (Dialogues 9.8–9.9: sucesión eterna, ¬WF), que
--        es consistente; sólo con el PUENTE separabilidad (T 1.1.7.3) ⇒ Patchwork
--        causal debe retractar una tesis.
--   §120 `RussellCorpus` (debate BBC 1948): toma el corte de Carroll (viola
--        PluralZAB) y el cuerno de la exención; consistente.
--   §121 `OppyCorpus` (naturalismo metafísico): naturalismo + A2 + A3 + STPrem ⇒ ⊥
--        (0 ax.); su opción necesaria cuesta ¬STPrem (premisa NUESTRA); bajo
--        indeterminismo el poder del fundamento no es azar; empate irreducible.
--   §122 Law: `law_symmetry_retracts` (con AsymDep); Law NO afirma la simetría.
--   §123 Dicotomía: contramodelo y precio. §124 ZAB debilitada: ZAB ⇒ ZAB1 ⇒ ZABMin,
--        estrictas; ZABMin basta para P5–P7. §125 `abyss_theorem_v315`,
--        `retraction_sheet`, ficha; §126 consistencia y mutantes; §127 tabla.
--  v3.16 (§128–§138): forma "Bell", precio por piso y estado del arte (Ivan t3421u/t3422u/t3424u).
--   §128 Hempel: `oppy_physical_vacuous` (0 ax.), `hempel_dilemma`, `oppy_label_only`.
--   §129 propensión ciega: `uniform_of_inv`, `uniform_lawlike`, `blind_propensity_trilemma`.
--   §130 regreso sin donante: `no_source_regress`, `wf_iff_source`; mutantes con fuente.
--   §131 `supreme316_theorem` (ZAB1 en lugar de ZAB; ZABMin para el primer fundamento).
--   §132 precio de cada premisa de los pisos 2–4; §133 empate de selección IRREDUCIBLE
--        (`tie_irreducible`): zona barata declarada.
--   §134 `abyss_theorem_v316`, `known_countermodels_v316`; §135 `bell_sheet_v316`;
--   §136 consistencia (MInfGround) y mutantes; §137 críticos verificados (Dasgupta,
--   Schmid, Bliss, Koons–Pruss...) y su precio; §138 tabla. Ninguna renuncia es
--   inconsistente: no hay jaque mate deductivo.
--  v3.17 (§139–§149): "cemento en las puertas baratas" (Ivan t3426u/t3427u/t3429u).
--   §139–§140 empate de selección: `total_selector_nonphysical`, `naturalist_selector_no_bearer`,
--        `nonuniform_iff_functional`, `tie_pincer`, `tie_theorem_v317` (el empate de
--        verosimilitud SIGUE irreducible; se encarece quedarse en él).
--   §141 rigidez: `inv_all_iff_rigid`, `rigidifier_not_definable`.
--   §142 "físico" como etiqueta: `label_naturalism_absorbs_theism`.
--   §143 regreso / ¬Patchwork: `hume_no_donor`, `branching_price`.
--   §144 Dasgupta: `dasgupta_concedes_ground`.  §145 ¬AsymDep: SIGUE BARATA.
--   §146 meta-teorema: `exits_finite_classification` (11 renuncias) + `each_exit_consistent`.
--   §147 `bell_sheet_v317`, `abyss_theorem_v317`; §148 consistencia y mutantes; §149 tabla.
--   Ninguna renuncia es inconsistente.
--  v3.18 (§150–§164): inducción, selección con contenido, AsymDep desde fuera (Ivan t3430u/t3431u).
--   §150 `InductiveReliability`, `uniform_no_induction` (medida uniforme ⇒ la inducción falla).
--   §151 `InvL`, `reliable_prefers_order`, `induction_selection_trichotomy` (V = legaliformidad,
--        fijada sin mirar p: corrige la tautología de umbral de §140).
--   §152 `induction_trilemma`, `induction_needs_borne_selector` (PUENTE declarado: medida objetiva
--        sobre historias = selección de la totalidad).
--   §153 `functional_value_gives_asymdep`, `asymdep_denial_needs_primary_evil` (teleosemántica).
--   §154 `oppy_full_price`; `dasgupta_is_A2` (declara que §144 es definicional);
--        `functional_selection_threshold` (declara la tautología de §140).
--   §155 `hume_no_total_bearer`, `regress_induction_price`; rigidez: medida cero NO lograda.
--   §156 punto fijo (Pearl): `pearl_unified`, `fix_unique` (la unicidad la da la premisa Nec).
--   §157 MDL/Solomonoff: `pointing_cost`, `table_law_same_tie`, `mdl_pincer`.
--   §158 Spinoza/Rowe: `spinoza_rowe_collapse`, `spinoza_pincer`.
--   §159 indiscernibles: `qualitative_twins_not_rigid`, `rigid_requires_haecceity`.
--   §160 anti-Dawkins: `threshold_naming_cost`, `zab_constant_no_pointing` (c_ag = PREMISA).
--   §161 anti-Rowe: `open_chain_no_best`, `tie_no_determination`, `tie_breaks_equivariance`,
--        `comparative_bill` (residuo SIMÉTRICO).
--   §162 `bell_sheet_v318` (columna "cartel"), `abyss_theorem_v318`; §163 consistencia y
--   mutantes; §164 tabla. Ninguna renuncia es inconsistente.
--  v3.19 (§165–§169): puentes anclados en el corpus del rival, asimetría acotada y barra libre
--  (Ivan t3435u/t3436u/t3437u).
--   §165 citas VERIFICADAS como campos de corpus: Carroll 2018 (arXiv:1802.02231v2, p. 14)
--        `carroll_reliability_price`; Papineau SEP "Naturalism" (rev. 2020) `papineau_retracts`
--        (condicional al PUENTE `MeasureBorne`, que queda declarado) y `papineau_survivor`;
--        Foot 2001 (pp. 5, 27, 33; verificada sólo en fuentes secundarias) `foot_law_incompatible`,
--        `foot_asymdep_denial_price`.
--   §166 `retraction_sheet_v319` (columna "retracta: cita"), `abyss_theorem_v319`.
--   §167 `AsymDepBounded c`, `law_asymmetry_bounded`, mutantes (mal sin portador; c no acotado),
--        `bounded_denial_price`, `unbounded_denial_price`.
--   §168 `OpenBarNaturalism`, `open_bar_inconsistent`; Núcleo 1 (Tenaza) `open_bar_core` + `core1_minimal`;
--        Núcleo 2 (inducción + natExhausts + A3 + STPrem + PUENTE) `open_bar_second_core` + `core2_minimal`;
--        `open_bar_doubly_refuted`, `cores_independent` (núcleos disjuntos). §169 tabla de axiomas.
--   §170 tabla "Bell" corregida (comentario; sustituye la tabla comentada de §162).
--        Lo refutado es el naturalismo de barra libre; ninguna renuncia es inconsistente.
--  Ninguna premisa no lógica es innegable: ver LITERATURE_v3_7.md y tabla final.
-- v3 (§14–§20, todo demostrado; ver tabla de axiomas v3 al final):
--  * `nec_existence_iff_dne`: "todo modelo del núcleo tiene un necesario" ⇔ DNE
--    (≡ LEM). Ambas direcciones sin axiomas. `theorem1b_iff_dne` idem para 1b.
--  * `theorem2a_constructive`: anti-Spinoza sin axiomas, para la variante ¬¬-estable
--    (la original requiere "double negation shift"; ver comentario §14).
--  * Cantor–Fine: `cantor_no_reification`, `fine_fact_grounding_inconsistent`,
--    `core_models_of_every_size` (estratificación).
--  * `fin_psr_not_enough`, `wf_path_constructive`, `wf_path_without_A2`,
--    `core_not_wellfounded`, `pruss_S5_countermodel` (el PSR débil NO da un
--    necesario ni siquiera en S5, con la definición dada).
--  * `genSub_core_iff`, `prod_core`, `m_poly_not_product`.
--  * Verificador finito: `FinModel.check_correct` (⇔ núcleo) y capas.
--
-- v3.1 (§20–§22): verificador partido en `chk_sound`/`chk_complete` (§20);
--  `wf_path_without_A2_own` (G propio del modelo, §21);
--  `weakA2World_S5(_constructive)` (WeakA2_World + simetría + transitividad +
--  A3 ⇒ necesario) y `weakA2World_S4_countermodel` (sin simetría falla) (§22).
-- v3.2 (§23–§24): capa ST (`ground_not_ST`, `indep_ST`); auto-refutación:
--  `A2_iff_sing_agg`, `hume_keeps_sing_drops_agg`, `finhume_keeps_finite_agg`;
--  Pruss proposicional: `pruss_weak_to_strong` (factividad + distribución +
--  PSR débil irrestricto ⇒ ¬¬ PSR fuerte, sin condición de marco),
--  `pruss_self_refutation`, `pruss_premises_consistent`,
--  `pruss_needs_distribution`.
-- v3.3 (§25–§34): PUENTE proposición ↔ entidad y ser no causado.
--  §25 ExProp Y := (w ↦ JointEx w Y) : W → Prop (nunca se inyecta en D:
--   `exprop_not_reification`, §29); ExplG w p := ∃ X Y, G w X Y ∧ JointEx w Y ∧
--   (∀ v, JointEx v Y → p v). `explG_factive`, `explG_dist` (0 axiomas).
--  §26 `A2_to_strongPSR_Ex`; `strongPSR_Ex_to_A2` sólo con `GroundInheritance`
--   (indispensable: `inheritance_needed`).
--  §27 `pruss_to_A2(_dn)`, `pruss_to_necessary_ground` (con ExplG).
--  §28 `restricted_weakPSR_escape`: PSR débil restringido a ExProps + S5 + A3,
--   sin necesario; la diagonal de Pruss no es ExProp.
--  §29 Puente genérico `ExplToGround`: `pruss_bridge_derives_A2(_dn)` para
--   CUALQUIER Expl y R; `pruss_bridge_chain` (⇒ núcleo, 1b, 2a, capa ST).
--  §30 `pruss_collapse_at_w0`, `global_nontriviality_impossible` (límites);
--   `nontrivial_pruss_model` (M3: todas las premisas + ambos puentes + sin
--   autoexplicación de contingentes + no trivial en w1).
--  §31 `pruss_fails_if_restricted_to_ExProp` (M_Pruss, w0 = 1).
--  §32 Ser no causado: `uncaused_routeA` (unicidad), `uncaused_routeB` (WF),
--   `uncaused_master_A/B` (+ capa ST), `uncaused_premises_consistent`.
--  §33 `fin_cover_necessary_ground(_classical)` (recíproco de §16).
--  §34 `st_implies_cont_derived`, `ground_not_ST_derived`, `indep_st_manifold`.
-- v3.4 (§35–§40):
--  §35 Grim Reaper: `grim_reaper_inconsistent` (0 ax), `grim_reaper_finite_consistent`
--   (0 ax); Patchwork como HIPÓTESIS: `patchwork_no_infinite_past`,
--   `infinite_past_without_patchwork`; `causal_finitism` (Patchwork causal ⇒
--   WellFounded, clásico: elección dependiente), `causal_patchwork_needed`;
--   `uncaused_from_causal_finitism` (requiere además inducedSG ⊆ orden causal).
--  §36 Conteo de Kolmogorov sobre decodificador arbitrario: `kolmogorov_counting`,
--   `compressible_lt`, `compressible_fraction`; el colapso epistémico del hecho
--   bruto es sólo ESQUEMA DE PREMISA (`UniformBruteCredence`), no teorema.
--  §37 Espaciotiempo por partes: `composite_contingent`, `located_contingent`,
--   `spacetime_by_parts`; `indep_rigid_block` (bloque rígido necesario).
--  §38 Boltzmann / multiverso: excluidos (problema de la medida, no de lógica).
--  §39 `encierro_master`, `encierro_disjunctive` (lista de 9 precios) y un
--   contramodelo por precio (`cm_noA1` … `cm_noBruteCF`): ninguno es redundante.
--  §40 `contrastive_trilemma(_dn)`, `contrastive_pairs_consistent`.
-- v3.5 (§42–§48): refuerzo de premisas (derivación, mínimo, coste).
--  §42 Recombinación fina (mecanismos locales + Lawful + Recombination) ⇒
--   Patchwork (`fine_implies_patchwork`); contramodelo `recombination_countermodel`;
--   coste `recombination_denial_cost` (composibilidad no compacta).
--  §43 `routeB_strong`: Corte (Fine) + CFweak ⇒ el no causado ES miembro de un
--   fundamento de Cont (sin NoCGN ni NoBrute); `routeB_gap_needed` (sin Corte
--   falla); `unity_gives_cfweak`; coste `uncaused_denial_cost` (regreso
--   infinito de necesarios y ningún orden causal con Patchwork).
--  §44 `diag_iff_strong_dn`: el fragmento mínimo eficaz del PSR débil (sólo
--   diagonales de ExProps) EQUIVALE al PSR fuerte ¬¬ sobre ExProps; precio de
--   Fitch `fitch_price` (verdad contingente inexplicable en todo mundo).
--  §45 Puente derivado: `inheritance_from_truthmaking` (SubDist + relevancia),
--   `relevance_from_hume` (recombinación humeana), coste `inheritance_denial_cost`.
--  §46 `noCGN_of_GDG`, coste `noCGN_denial_cost`.
--  §47 `encierro_v35` (5 precios; A1 derivada), `encierro_v35_disjunctive`,
--   `a3_denial_cost`, `st_denial_cost`.
--  §48 Mutantes K1–K5 (`mutant_noA3` … `mutant_noUncaused`, `mutant_kill_table`).
--  Lo que NO se demuestra: que el PSR débil irrestricto, los puentes, la
--  herencia, NoCGN, NoBrute, WF o la dependencia de la variedad sean
--  verdaderos; sólo las relaciones lógicas entre ellos y sus contramodelos.
-- ============================================================

-- ============================================================
-- 0. PURE KERNEL LEMMAS ON Nat.le (zero version dependencies)
-- ============================================================
private theorem le_trans' {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem succ_le_succ' {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem zero_le' : ∀ n : Nat, 0 ≤ n
  | 0 => Nat.le.refl
  | n + 1 => Nat.le.step (zero_le' n)

private theorem le_add_right' (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (le_add_right' a b)

private theorem le_add_left' (a : Nat) : ∀ b : Nat, b ≤ a + b
  | 0 => zero_le' a
  | b + 1 => succ_le_succ' (le_add_left' a b)

private theorem le_of_succ_le_succ' {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b := by
  cases h with
  | refl => exact Nat.le.refl
  | step h' => exact le_trans' (Nat.le.step Nat.le.refl) h'

private theorem not_succ_le_self' : ∀ n : Nat, (n + 1 ≤ n) → False
  | 0, h => by cases h
  | n + 1, h => not_succ_le_self' n (le_of_succ_le_succ' h)

-- ============================================================
-- 1. MODAL STRUCTURE WITH RIGID PLURALS & OPTIONAL MEREOLOGY (BASE K)
-- ============================================================
structure Model where
  W    : Type
  R    : W → W → Prop
  D    : Type
  E    : W → D → Prop
  G    : W → (D → Prop) → (D → Prop) → Prop
  Part : D → D → Prop := fun _ _ => False -- Part x y := "x is a part of y"

namespace Model

def Cont (M : Model) (w : M.W) (x : M.D) : Prop :=
  M.E w x ∧ ∃ v, M.R w v ∧ ¬ M.E v x

-- Necesidad débil / doblemente negada (válida en lógica constructiva)
def NecExConstructive (M : Model) (w : M.W) (x : M.D) : Prop :=
  M.E w x ∧ ∀ v, M.R w v → ¬ ¬ M.E v x

-- Necesidad clásica estándar
def NecEx (M : Model) (w : M.W) (x : M.D) : Prop :=
  M.E w x ∧ ∀ v, M.R w v → M.E v x

def JointEx (M : Model) (w : M.W) (Y : M.D → Prop) : Prop :=
  ∀ y, Y y → M.E w y

def Disjoint (M : Model) (X Y : M.D → Prop) : Prop :=
  ∀ x, X x → ¬ Y x

def SubPlural (M : Model) (X Y : M.D → Prop) : Prop :=
  ∀ x, X x → Y x

def ProperSub (M : Model) (X Y : M.D → Prop) : Prop :=
  M.SubPlural X Y ∧ ∃ y, Y y ∧ ¬ X y

def Without (M : Model) (X : M.D → Prop) (u : M.D) : M.D → Prop :=
  fun x => X x ∧ x ≠ u

-- Poder no-determinista: formulación positiva del Teorema 2
def IndeterministicPower (M : Model) (w0 : M.W) (X Y : M.D → Prop) : Prop :=
  M.G w0 X Y ∧ ∃ v, M.R w0 v ∧ M.JointEx v X ∧ ¬ M.JointEx v Y

-- ============================================================
-- 2. 3-AXIOM CORE OF F* (arbitrary Kripke frame; see frame_characterization)
-- ============================================================
structure CoreAxioms (M : Model) (w0 : M.W) : Prop where
  A1 : ∃ x, M.Cont w0 x
  A2 : ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → ∃ X, M.G w0 X Y
  A3 : ∀ (w : M.W) (X Y : M.D → Prop), M.G w X Y →
       (∃ x, X x) ∧ M.JointEx w X ∧ M.JointEx w Y ∧ M.Disjoint X Y

-- LEMMA 1 (100% Constructivo): Joint contingency without Subtraction
theorem lemma1_joint_contingency
    (M : Model) (w0 : M.W) (Y : M.D → Prop)
    (hNE : ∃ y, Y y) (hCont : ∀ y, Y y → M.Cont w0 y) :
    M.JointEx w0 Y ∧ ∃ v, M.R w0 v ∧ ¬ M.JointEx v Y := by
  constructor
  · intro y hy
    exact (hCont y hy).1
  · cases hNE with
    | intro a ha =>
      cases (hCont a ha).2 with
      | intro v hv =>
        exact ⟨v, hv.1, fun hJ => hv.2 (hJ a ha)⟩

-- THEOREM 1a (100% Constructivo): Non-empty, strictly external, non-contingent ground
theorem theorem1a_constructive_ground
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ∃ X, M.G w0 X (M.Cont w0) ∧
         (∃ u, X u) ∧
         (∀ u, X u → M.NecExConstructive w0 u) ∧
         M.Disjoint X (M.Cont w0) := by
  cases ax.A2 (M.Cont w0) ax.A1 (fun _ h => h) with
  | intro X hGX =>
    have hA3 := ax.A3 w0 X (M.Cont w0) hGX
    refine ⟨X, hGX, hA3.1, ?_, hA3.2.2.2⟩
    intro u hu
    have hEu : M.E w0 u := hA3.2.1 u hu
    exact ⟨hEu, fun v hRv hNotEv => hA3.2.2.2 u hu ⟨hEu, ⟨v, hRv, hNotEv⟩⟩⟩

-- THEOREM 1b (Clásico aislado): Strong necessity via double-negation elimination
theorem theorem1b_pure_necessary_ground
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ∃ X, M.G w0 X (M.Cont w0) ∧
         (∃ u, X u) ∧
         (∀ u, X u → M.NecEx w0 u) ∧
         M.Disjoint X (M.Cont w0) := by
  cases theorem1a_constructive_ground M w0 ax with
  | intro X hX =>
    refine ⟨X, hX.1, hX.2.1, ?_, hX.2.2.2⟩
    intro u hu
    have hC := hX.2.2.1 u hu
    exact ⟨hC.1, fun v hRv => Classical.byContradiction (hC.2 v hRv)⟩

-- THEOREM 2a: Inconsistency of necessitating grounding (anti-Spinoza / anti-collapse)
def NecessitatingGrounding (M : Model) (w0 : M.W) : Prop :=
  ∀ X Y, M.G w0 X Y → ∀ v, M.R w0 v → M.JointEx v X → M.JointEx v Y

theorem theorem2a_no_necessitating_grounding
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ¬ M.NecessitatingGrounding w0 := by
  intro hNecG
  cases theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    have hJC := lemma1_joint_contingency M w0 (M.Cont w0) ax.A1 (fun _ h => h)
    cases hJC.2 with
    | intro v hv =>
      have hExXv : M.JointEx v X := fun u hu => (hX.2.2.1 u hu).2 v hv.1
      exact hv.2 (hNecG X (M.Cont w0) hX.1 v hv.1 hExXv)

-- THEOREM 2b: Total underdetermination by ALL necessary reality and contingency of G
theorem theorem2b_total_necessary_underdetermination
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ∃ X v, M.G w0 X (M.Cont w0) ∧
           M.R w0 v ∧
           M.JointEx v (M.NecEx w0) ∧
           M.JointEx v X ∧
           ¬ M.JointEx v (M.Cont w0) ∧
           ¬ M.G v X (M.Cont w0) := by
  cases theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    have hJC := lemma1_joint_contingency M w0 (M.Cont w0) ax.A1 (fun _ h => h)
    cases hJC.2 with
    | intro v hv =>
      have hAllNecV : M.JointEx v (M.NecEx w0) := fun z hz => hz.2 v hv.1
      have hExXv : M.JointEx v X := fun u hu => (hX.2.2.1 u hu).2 v hv.1
      have hNotGv : ¬ M.G v X (M.Cont w0) := fun hGv =>
        hv.2 (ax.A3 v X (M.Cont w0) hGv).2.2.1
      exact ⟨X, v, hX.1, hv.1, hAllNecV, hExXv, hv.2, hNotGv⟩

-- THEOREM 2c: Positive framing — necessary ground exercises indeterministic power
theorem theorem2c_indeterministic_power
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ∃ X, M.IndeterministicPower w0 X (M.Cont w0) ∧
         (∀ u, X u → M.NecEx w0 u) := by
  cases theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    have hJC := lemma1_joint_contingency M w0 (M.Cont w0) ax.A1 (fun _ h => h)
    cases hJC.2 with
    | intro v hv =>
      have hExXv : M.JointEx v X := fun u hu => (hX.2.2.1 u hu).2 v hv.1
      exact ⟨X, ⟨hX.1, ⟨v, hv.1, hExXv, hv.2⟩⟩, hX.2.2.1⟩

-- THEOREM 4 (100% Constructivo): A3 already entails strict irreflexivity
theorem theorem4_irreflexive_grounding
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ∀ w X, ¬ M.G w X X := by
  intro w X hG
  have hA3 := ax.A3 w X X hG
  cases hA3.1 with
  | intro x hx => exact hA3.2.2.2 x hx hx

-- ============================================================
-- 3. OPTIONAL MODULAR TOWER (+S4, +Univ, +M, +Uniq, +Asym, +Mereo)
-- ============================================================
def Transitive (M : Model) : Prop :=
  ∀ w1 w2 w3, M.R w1 w2 → M.R w2 w3 → M.R w1 w3

theorem layer_s4_stable_necessity
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (hTrans : M.Transitive) :
    ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ u, X u) ∧
         (∀ u, X u → ∀ v, M.R w0 v → M.NecEx v u) := by
  cases theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    refine ⟨X, hX.1, hX.2.1, ?_⟩
    intro u hu v hRv
    have hNec := hX.2.2.1 u hu
    constructor
    · exact hNec.2 v hRv
    · intro w hVw
      exact hNec.2 w (hTrans w0 v w hRv hVw)

def UniversalFrom (M : Model) (w0 : M.W) : Prop :=
  ∀ v, M.R w0 v

theorem layer_universal_metaphysical_necessity
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (hUniv : M.UniversalFrom w0) :
    ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ u, X u) ∧
         (∀ u, X u → ∀ v, M.E v u) := by
  cases theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    refine ⟨X, hX.1, hX.2.1, ?_⟩
    intro u hu v
    exact (hX.2.2.1 u hu).2 v (hUniv v)

def Irredundant (M : Model) (w0 : M.W) : Prop :=
  ∀ X Y, M.G w0 X Y → ∀ Z, M.ProperSub Z X → ¬ M.G w0 Z Y

theorem layer_irredundant_indispensability
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (hIrr : M.Irredundant w0) :
    ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ u, X u) ∧
         (∀ u, X u → M.NecEx w0 u ∧ ¬ M.G w0 (M.Without X u) (M.Cont w0)) := by
  cases theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    refine ⟨X, hX.1, hX.2.1, ?_⟩
    intro u hu
    constructor
    · exact hX.2.2.1 u hu
    · have hProp : M.ProperSub (M.Without X u) X :=
        ⟨fun _ hx => hx.1, ⟨u, hu, fun h => h.2 rfl⟩⟩
      exact hIrr X (M.Cont w0) hX.1 (M.Without X u) hProp

-- Structural grounding asymmetry (Fine-style)
def Asymmetric (M : Model) (w : M.W) : Prop :=
  ∀ X Y, M.G w X Y → ¬ M.G w Y X

-- Mereological existential dependence (independent layer; see M_theseus)
def MereoDep (M : Model) : Prop :=
  ∀ w x y, M.Part x y → M.E w y → M.E w x

-- LEMA de capa (antes "Teorema 3"): es un despliegue casi directo de
-- MereoDep + NecEx; se presenta honestamente como lema, no como teorema fuerte.
-- El resultado no trivial de la capa es `layer_mereo_closure_stable` abajo.
theorem lemma_mereo_closure
    (M : Model) (w0 : M.W) (hMereo : M.MereoDep)
    (u : M.D) (hNecU : M.NecEx w0 u) :
    ∀ p, M.Part p u → M.NecEx w0 p ∧ ¬ M.Cont w0 p := by
  intro p hPart
  have hNecP : M.NecEx w0 p :=
    ⟨hMereo w0 p u hPart hNecU.1, fun v hRv => hMereo v p u hPart (hNecU.2 v hRv)⟩
  refine ⟨hNecP, ?_⟩
  intro hContP
  cases hContP.2 with
  | intro v hv => exact hv.2 (hNecP.2 v hv.1)

theorem layer_mereologically_pure_ground
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (hMereo : M.MereoDep) :
    ∃ X, M.G w0 X (M.Cont w0) ∧
         (∃ u, X u) ∧
         (∀ u, X u → ∀ p, M.Part p u → M.NecEx w0 p ∧ ¬ M.Cont w0 p) := by
  cases theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    exact ⟨X, hX.1, hX.2.1, fun u hu => lemma_mereo_closure M w0 hMereo u (hX.2.2.1 u hu)⟩

-- Alias retrocompatible del nombre antiguo (mismo enunciado).
theorem theorem3_no_contingent_parts
    (M : Model) (w0 : M.W) (hMereo : M.MereoDep)
    (u : M.D) (hNecU : M.NecEx w0 u) :
    ∀ p, M.Part p u → M.NecEx w0 p ∧ ¬ M.Cont w0 p :=
  lemma_mereo_closure M w0 hMereo u hNecU

-- Clausura reflexivo-transitiva de Part. MereoDep sólo habla de partes
-- INMEDIATAS y no se asume que Part sea transitiva; por eso extenderla a
-- cadenas requiere inducción (no es un despliegue de la definición).
inductive PartStar (M : Model) : M.D → M.D → Prop where
  | refl (x : M.D) : PartStar M x x
  | step {x y z : M.D} : M.Part x y → PartStar M y z → PartStar M x z

theorem mereoDep_star (M : Model) (hMereo : M.MereoDep) {x y : M.D}
    (h : M.PartStar x y) : ∀ w, M.E w y → M.E w x := by
  induction h with
  | refl _ => exact fun _ hE => hE
  | step hP _ ih => exact fun w hE => hMereo w _ _ hP (ih w hE)

-- Contagio ascendente: bajo MereoDep, todo todo (existente en w0) que tenga
-- una parte iterada contingente es contingente. Constructivo.
theorem contingency_propagates_up
    (M : Model) (w0 : M.W) (hMereo : M.MereoDep) {p y : M.D}
    (hPS : M.PartStar p y) (hC : M.Cont w0 p) (hEy : M.E w0 y) : M.Cont w0 y := by
  cases hC.2 with
  | intro v hv => exact ⟨hEy, v, hv.1, fun hEv => hv.2 (mereoDep_star M hMereo hPS v hEv)⟩

-- Resultado fuerte de la capa Mereo (+S4): existe un fundamento X de toda la
-- contingencia tal que TODA la clausura mereológica iterada de X es necesaria
-- en w0, no contingente, y establemente necesaria en cada mundo accesible.
-- No trivial: combina A2 + A3 + eliminación de doble negación + inducción
-- sobre cadenas de partes + transitividad. Sin MereoDep falla (M_theseus).
theorem layer_mereo_closure_stable
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hMereo : M.MereoDep) (hTrans : M.Transitive) :
    ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ x, X x) ∧
      ∀ x, X x → ∀ p, M.PartStar p x →
        M.NecEx w0 p ∧ ¬ M.Cont w0 p ∧ (∀ v, M.R w0 v → M.NecEx v p) := by
  cases theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    refine ⟨X, hX.1, hX.2.1, ?_⟩
    intro x hx p hp
    have hNx := hX.2.2.1 x hx
    have hNp : M.NecEx w0 p :=
      ⟨mereoDep_star M hMereo hp w0 hNx.1,
       fun v hRv => mereoDep_star M hMereo hp v (hNx.2 v hRv)⟩
    refine ⟨hNp, ?_, ?_⟩
    · intro hC
      cases hC.2 with
      | intro v hv => exact hv.2 (hNp.2 v hv.1)
    · intro v hRv
      exact ⟨hNp.2 v hRv, fun w hvw => hNp.2 w (hTrans w0 v w hRv hvw)⟩

-- Unicidad a partir de dos premisas explícitas. OJO (honestidad): NO son
-- "independientes" de la conclusión. Bajo A3 + NoCGN, NoBrute es EQUIVALENTE
-- a "hay a lo sumo un necesario" (`noBrute_iff_atMostOneNecessary`).
-- Cada premisa por sí sola no basta: `noBrute_without_noCGN` (M_max) y
-- `noCGN_without_noBrute` (M_poly).
def NoContingentGroundsNecessary (M : Model) (w0 : M.W) : Prop :=
  ∀ X Y, M.G w0 X Y → (∀ y, Y y → M.NecEx w0 y) → ∀ x, X x → M.NecEx w0 x

-- "PSR para necesarios": toda pluralidad de ≥2 necesarios tiene fundamento.
def NoBruteNecessaryMultiplicity (M : Model) (w0 : M.W) : Prop :=
  ∀ Y : M.D → Prop,
    (∃ y1 y2, Y y1 ∧ Y y2 ∧ y1 ≠ y2) →
    (∀ y, Y y → M.NecEx w0 y) →
    ∃ X, M.G w0 X Y

theorem layer_derived_global_uniqueness
    (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hNoCGN : M.NoContingentGroundsNecessary w0)
    (hNoMult : M.NoBruteNecessaryMultiplicity w0) :
    ∃ u, M.NecEx w0 u ∧
         (∀ v, M.NecEx w0 v → v = u) ∧
         (∀ X, M.G w0 X (M.Cont w0) → ∀ x, X x ↔ x = u) := by
  cases theorem1b_pure_necessary_ground M w0 ax with
  | intro X0 hX0 =>
    cases hX0.2.1 with
    | intro u hu =>
      have hNecU : M.NecEx w0 u := hX0.2.2.1 u hu
      have hUniq : ∀ v, M.NecEx w0 v → v = u := by
        intro v hNecV
        exact Classical.byContradiction fun hNeq => by
          have hMult : ∃ y1 y2, M.NecEx w0 y1 ∧ M.NecEx w0 y2 ∧ y1 ≠ y2 :=
            ⟨v, u, hNecV, hNecU, hNeq⟩
          cases hNoMult (M.NecEx w0) hMult (fun _ h => h) with
          | intro Z hGZ =>
            have hA3 := ax.A3 w0 Z (M.NecEx w0) hGZ
            cases hA3.1 with
            | intro z hz =>
              have hNecZ : M.NecEx w0 z := hNoCGN Z (M.NecEx w0) hGZ (fun _ h => h) z hz
              exact hA3.2.2.2 z hz hNecZ
      refine ⟨u, hNecU, hUniq, ?_⟩
      intro X hGX x
      have hA3X := ax.A3 w0 X (M.Cont w0) hGX
      constructor
      · intro hx
        have hNecX : M.NecEx w0 x := by
          constructor
          · exact hA3X.2.1 x hx
          · intro w hRw
            exact Classical.byContradiction fun hNotE =>
              hA3X.2.2.2 x hx ⟨hA3X.2.1 x hx, ⟨w, hRw, hNotE⟩⟩
        exact hUniq x hNecX
      · intro heq
        cases hA3X.1 with
        | intro y hy =>
          have hNecY : M.NecEx w0 y := by
            constructor
            · exact hA3X.2.1 y hy
            · intro w hRw
              exact Classical.byContradiction fun hNotE =>
                hA3X.2.2.2 y hy ⟨hA3X.2.1 y hy, ⟨w, hRw, hNotE⟩⟩
          have hyu : y = u := hUniq y hNecY
          rw [heq, ← hyu]
          exact hy

theorem core_A3_weak (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ∀ X Y, M.G w0 X Y → (∃ x, X x) ∧ M.Disjoint X Y :=
  fun X Y h => ⟨(ax.A3 w0 X Y h).1, (ax.A3 w0 X Y h).2.2.2⟩

-- NoBrute ⇔ a lo sumo un necesario (bajo A3-débil + NoCGN). Constructivo.
theorem noBrute_iff_atMostOneNecessary (M : Model) (w0 : M.W)
    (hA3 : ∀ X Y, M.G w0 X Y → (∃ x, X x) ∧ M.Disjoint X Y)
    (hNoCGN : M.NoContingentGroundsNecessary w0) :
    M.NoBruteNecessaryMultiplicity w0 ↔
      ¬ ∃ a b, M.NecEx w0 a ∧ M.NecEx w0 b ∧ a ≠ b := by
  constructor
  · intro hNB hTwo
    cases hNB (M.NecEx w0) hTwo (fun _ h => h) with
    | intro Z hGZ =>
      cases (hA3 Z (M.NecEx w0) hGZ).1 with
      | intro z hz =>
        exact (hA3 Z (M.NecEx w0) hGZ).2 z hz
          (hNoCGN Z (M.NecEx w0) hGZ (fun _ h => h) z hz)
  · intro hNo Y hMult hAll
    cases hMult with
    | intro a h1 =>
      cases h1 with
      | intro b h2 =>
        exact False.elim (hNo ⟨a, b, hAll a h2.1, hAll b h2.2.1, h2.2.2⟩)

-- NoBrute + NoCGN + A3 ⇒ a lo sumo un necesario (forma constructiva ¬ a ≠ b).
theorem at_most_one_necessary (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hNoCGN : M.NoContingentGroundsNecessary w0)
    (hNoMult : M.NoBruteNecessaryMultiplicity w0) :
    ∀ a b, M.NecEx w0 a → M.NecEx w0 b → ¬ a ≠ b := by
  intro a b ha hb hne
  exact (noBrute_iff_atMostOneNecessary M w0 (core_A3_weak M w0 ax) hNoCGN).mp
    hNoMult ⟨a, b, ha, hb, hne⟩

-- Axiomas del núcleo por separado (para enunciar independencia).
def AxA1 (M : Model) (w0 : M.W) : Prop := ∃ x, M.Cont w0 x
def AxA2 (M : Model) (w0 : M.W) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → ∃ X, M.G w0 X Y
def AxA3 (M : Model) : Prop :=
  ∀ (w : M.W) (X Y : M.D → Prop), M.G w X Y →
    (∃ x, X x) ∧ M.JointEx w X ∧ M.JointEx w Y ∧ M.Disjoint X Y

theorem coreAxioms_iff (M : Model) (w0 : M.W) :
    M.CoreAxioms w0 ↔ M.AxA1 w0 ∧ M.AxA2 w0 ∧ M.AxA3 :=
  ⟨fun ax => ⟨ax.A1, ax.A2, ax.A3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

-- Conclusiones de las capas +S4 y +Univ (para enunciar su independencia).
def S4Conclusion (M : Model) (w0 : M.W) : Prop :=
  ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ x, X x) ∧
       (∀ x, X x → ∀ v, M.R w0 v → M.NecEx v x)

def UnivConclusion (M : Model) (w0 : M.W) : Prop :=
  ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ x, X x) ∧ (∀ x, X x → ∀ v, M.E v x)

end Model

-- ============================================================
-- 4. METATHEORY 1: M3 (FULL CONSISTENCY + NO EMPTY WORLD + NO SUBTRACTION)
-- ============================================================
inductive W3 where | w0 | w1 | w2
inductive D3 where | u | a | b

def E3 : W3 → D3 → Prop
  | .w0, .u => True | .w0, .a => True  | .w0, .b => True
  | .w1, .u => True | .w1, .a => True  | .w1, .b => False
  | .w2, .u => True | .w2, .a => False | .w2, .b => True

def M3 : Model where
  W := W3
  R := fun _ _ => True
  D := D3
  E := E3
  G := fun w X Y =>
    (∀ x, X x ↔ x = .u) ∧ (∃ y, Y y) ∧ (∀ y, Y y → E3 w y ∧ y ≠ .u)

theorem m3_core : M3.CoreAxioms .w0 :=
  { A1 := ⟨.a, trivial, ⟨.w2, trivial, fun h => h⟩⟩
    A2 := by
      intro Y hNE hAll
      refine ⟨fun x => x = .u, fun _ => Iff.rfl, hNE, ?_⟩
      intro y hy
      refine ⟨(hAll y hy).1, ?_⟩
      intro heq
      rw [heq] at hy
      cases (hAll .u hy).2 with
      | intro v hv => cases v <;> exact hv.2 trivial
    A3 := by
      intro w X Y hG
      refine ⟨⟨.u, (hG.1 .u).mpr rfl⟩, ?_, ?_, ?_⟩
      · intro x hx
        have heq : x = .u := (hG.1 x).mp hx
        rw [heq]; cases w <;> exact trivial
      · intro y hy
        exact (hG.2.2 y hy).1
      · intro x hx hy
        have heq : x = .u := (hG.1 x).mp hx
        exact (hG.2.2 x hy).2 heq }

theorem m3_all_layers :
    M3.Transitive ∧ M3.UniversalFrom .w0 ∧ M3.Irredundant .w0 ∧
    M3.NoContingentGroundsNecessary .w0 ∧ M3.NoBruteNecessaryMultiplicity .w0 := by
  refine ⟨fun _ _ _ _ _ => trivial, fun _ => trivial, ?_, ?_, ?_⟩
  · intro X Y hG Z hProp hGZ
    cases hProp.2 with
    | intro y hy =>
      have heq : y = .u := (hG.1 y).mp hy.1
      have hZu : Z .u := (hGZ.1 .u).mpr rfl
      rw [heq] at hy
      exact hy.2 hZu
  · intro X Y hG hAllNec x _
    cases hG.2.1 with
    | intro y hy =>
      have hNecY := hAllNec y hy
      cases y with
      | u => exact False.elim ((hG.2.2 .u hy).2 rfl)
      | a => exact False.elim (hNecY.2 .w2 trivial)
      | b => exact False.elim (hNecY.2 .w1 trivial)
  · intro Y hMult hAllNec
    cases hMult with
    | intro y1 hy1 =>
      cases hy1 with
      | intro y2 hy2 =>
        have h1 : y1 = .u := by
          cases y1 with
          | u => rfl
          | a => exact False.elim ((hAllNec .a hy2.1).2 .w2 trivial)
          | b => exact False.elim ((hAllNec .b hy2.1).2 .w1 trivial)
        have h2 : y2 = .u := by
          cases y2 with
          | u => rfl
          | a => exact False.elim ((hAllNec .a hy2.2.1).2 .w2 trivial)
          | b => exact False.elim ((hAllNec .b hy2.2.1).2 .w1 trivial)
        exact False.elim (hy2.2.2 (by rw [h1, h2]))

theorem m3_no_empty_world : ∀ w, ∃ x, M3.Cont w x := by
  intro w
  cases w with
  | w0 => exact ⟨.a, trivial, ⟨.w2, trivial, fun h => h⟩⟩
  | w1 => exact ⟨.a, trivial, ⟨.w2, trivial, fun h => h⟩⟩
  | w2 => exact ⟨.b, trivial, ⟨.w1, trivial, fun h => h⟩⟩

theorem m3_subtraction_fails :
    ¬ ∃ v, M3.R .w0 v ∧ ∀ x, M3.Cont .w0 x → ¬ M3.E v x := by
  intro h
  cases h with
  | intro v hv =>
    cases v with
    | w0 => exact hv.2 .a ⟨trivial, ⟨.w2, trivial, fun f => f⟩⟩ trivial
    | w1 => exact hv.2 .a ⟨trivial, ⟨.w2, trivial, fun f => f⟩⟩ trivial
    | w2 => exact hv.2 .b ⟨trivial, ⟨.w1, trivial, fun f => f⟩⟩ trivial

-- ============================================================
-- 5. METATHEORY 2: NON-UNIQUENESS OF CORE + S4 + Univ + M (MODEL M_poly)
-- ============================================================
inductive D4 where | u1 | u2 | a | b

def E4 : W3 → D4 → Prop
  | .w0, _ => True
  | .w1, .u1 => True | .w1, .u2 => True | .w1, .a => True  | .w1, .b => False
  | .w2, .u1 => True | .w2, .u2 => True | .w2, .a => False | .w2, .b => True

def M_poly : Model where
  W := W3
  R := fun _ _ => True
  D := D4
  E := E4
  G := fun w X Y =>
    (∀ x, X x ↔ (x = .u1 ∨ x = .u2)) ∧
    (∃ y, Y y) ∧
    (∀ y, Y y → E4 w y ∧ y ≠ .u1 ∧ y ≠ .u2)

theorem m_poly_non_uniqueness :
    M_poly.CoreAxioms .w0 ∧
    M_poly.Transitive ∧
    M_poly.UniversalFrom .w0 ∧
    M_poly.Irredundant .w0 ∧
    M_poly.NoContingentGroundsNecessary .w0 ∧
    ∃ n1 n2, M_poly.NecEx .w0 n1 ∧ M_poly.NecEx .w0 n2 ∧ n1 ≠ n2 := by
  refine ⟨?_, fun _ _ _ _ _ => trivial, fun _ => trivial, ?_, ?_, ?_⟩
  · exact
      { A1 := ⟨.a, trivial, ⟨.w2, trivial, fun h => h⟩⟩
        A2 := by
          intro Y hNE hAll
          refine ⟨fun x => x = .u1 ∨ x = .u2, fun _ => Iff.rfl, hNE, ?_⟩
          intro y hy
          refine ⟨(hAll y hy).1, ?_, ?_⟩
          · intro heq
            rw [heq] at hy
            cases (hAll .u1 hy).2 with
            | intro v hv => cases v <;> exact hv.2 trivial
          · intro heq
            rw [heq] at hy
            cases (hAll .u2 hy).2 with
            | intro v hv => cases v <;> exact hv.2 trivial
        A3 := by
          intro w X Y hG
          refine ⟨⟨.u1, (hG.1 .u1).mpr (Or.inl rfl)⟩, ?_, ?_, ?_⟩
          · intro x hx
            cases (hG.1 x).mp hx with
            | inl h1 => rw [h1]; cases w <;> exact trivial
            | inr h2 => rw [h2]; cases w <;> exact trivial
          · intro y hy
            exact (hG.2.2 y hy).1
          · intro x hx hy
            cases (hG.1 x).mp hx with
            | inl h1 => exact (hG.2.2 x hy).2.1 h1
            | inr h2 => exact (hG.2.2 x hy).2.2 h2 }
  · intro X Y hG Z hProp hGZ
    cases hProp.2 with
    | intro y hy =>
      cases (hG.1 y).mp hy.1 with
      | inl h1 =>
        rw [h1] at hy
        exact hy.2 ((hGZ.1 .u1).mpr (Or.inl rfl))
      | inr h2 =>
        rw [h2] at hy
        exact hy.2 ((hGZ.1 .u2).mpr (Or.inr rfl))
  · intro X Y hG hAllNec x _
    cases hG.2.1 with
    | intro y hy =>
      have hNecY := hAllNec y hy
      cases y with
      | u1 => exact False.elim ((hG.2.2 .u1 hy).2.1 rfl)
      | u2 => exact False.elim ((hG.2.2 .u2 hy).2.2 rfl)
      | a => exact False.elim (hNecY.2 .w2 trivial)
      | b => exact False.elim (hNecY.2 .w1 trivial)
  · refine ⟨.u1, .u2, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩, fun h => by cases h⟩
    · intro v _; cases v <;> exact trivial
    · intro v _; cases v <;> exact trivial

-- M_poly viola explícitamente NoBrute ("PSR para necesarios").
theorem m_poly_not_noBrute : ¬ M_poly.NoBruteNecessaryMultiplicity .w0 := by
  intro hNB
  have hNec : ∀ y : D4, (y = .u1 ∨ y = .u2) → M_poly.NecEx .w0 y := by
    intro y hy
    cases hy with
    | inl h1 => cases h1; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
    | inr h2 => cases h2; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
  cases hNB (fun x : D4 => x = .u1 ∨ x = .u2)
      ⟨.u1, .u2, Or.inl rfl, Or.inr rfl, fun h => by cases h⟩ hNec with
  | intro X hG => exact (hG.2.2 .u1 (Or.inl rfl)).2.1 rfl

-- NoCGN sin NoBrute no da unicidad (contramodelo M_poly).
theorem noCGN_without_noBrute :
    M_poly.CoreAxioms .w0 ∧ M_poly.NoContingentGroundsNecessary .w0 ∧
    ¬ M_poly.NoBruteNecessaryMultiplicity .w0 ∧
    ∃ n1 n2, M_poly.NecEx .w0 n1 ∧ M_poly.NecEx .w0 n2 ∧ n1 ≠ n2 :=
  ⟨m_poly_non_uniqueness.1, m_poly_non_uniqueness.2.2.2.2.1, m_poly_not_noBrute,
   m_poly_non_uniqueness.2.2.2.2.2⟩

-- ============================================================
-- 6. METATHEORY 3: HUME-EDWARDS SEPARATION (PSR individual ∧ ¬A2: enunciado explícito)
-- ============================================================
inductive W2 where | w0 | w1

def E_hume : W2 → Nat → Prop
  | .w0, _ => True
  | .w1, _ => False

def M_Hume : Model where
  W := W2
  R := fun _ _ => True
  D := Nat
  E := E_hume
  G := fun w X Y =>
    w = .w0 ∧ ∃ n : Nat, (∀ x, X x ↔ x = n + 1) ∧ (∀ y, Y y ↔ y = n)

theorem m_hume_separation :
    (∃ x, M_Hume.Cont .w0 x) ∧
    (∀ w X Y, M_Hume.G w X Y →
      (∃ x, X x) ∧ M_Hume.JointEx w X ∧ M_Hume.JointEx w Y ∧ M_Hume.Disjoint X Y) ∧
    (∀ y, M_Hume.Cont .w0 y → ∃ X, M_Hume.G .w0 X (fun z => z = y)) ∧
    ¬ (∀ Y : M_Hume.D → Prop, (∃ y, Y y) → (∀ y, Y y → M_Hume.Cont .w0 y) →
        ∃ X, M_Hume.G .w0 X Y) ∧
    ¬ ∃ u, M_Hume.NecEx .w0 u := by
  refine ⟨⟨(0 : Nat), trivial, ⟨.w1, trivial, fun h => h⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro w X Y hG
    cases hG.2 with
    | intro n hn =>
      refine ⟨⟨n + 1, (hn.1 (n + 1)).mpr rfl⟩, ?_, ?_, ?_⟩
      · intro x _; rw [hG.1]; exact trivial
      · intro y _; rw [hG.1]; exact trivial
      · intro x hx hy
        have h1 : x = n + 1 := (hn.1 x).mp hx
        have h2 : x = n := (hn.2 x).mp hy
        have hEq : n + 1 = n := by rw [← h1, h2]
        exact not_succ_le_self' n (by rw [hEq]; exact Nat.le.refl)
  · intro y _
    exact ⟨fun x => x = Nat.succ y, rfl, ⟨y, fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩
  · intro hA2
    cases hA2 (fun z : Nat => z = 0 ∨ z = 1) ⟨(0 : Nat), Or.inl rfl⟩
        (fun _ _ => ⟨trivial, .w1, trivial, fun h => h⟩) with
    | intro X hG =>
      cases hG.2 with
      | intro n hn =>
        have h0 : (0 : Nat) = n := (hn.2 (0 : Nat)).mp (Or.inl rfl)
        have h1 : (1 : Nat) = n := (hn.2 (1 : Nat)).mp (Or.inr rfl)
        exact Nat.succ_ne_zero 0 (h1.trans h0.symm)
  · intro ⟨_, hNec⟩
    exact hNec.2 .w1 trivial

-- ============================================================
-- 7. METATHEORY 4: M_plus (CONSISTENCY WITH ASYMMETRY & MEREODEP)
-- ============================================================
inductive Dp where | u | a | b | c

def Ep : W3 → Dp → Prop
  | .w0, _  => True
  | .w1, .u => True | .w1, .a => True  | .w1, .b => False | .w1, .c => False
  | .w2, .u => True | .w2, .a => False | .w2, .b => True  | .w2, .c => False

def PartP : Dp → Dp → Prop
  | x, y => x = y ∨ (x = .a ∧ y = .c) ∨ (x = .b ∧ y = .c)

def M_plus : Model where
  W    := W3
  R    := fun _ _ => True
  D    := Dp
  E    := Ep
  Part := PartP
  G    := fun w X Y =>
    (∀ x, X x ↔ x = .u) ∧ (∃ y, Y y) ∧ (∀ y, Y y → Ep w y ∧ y ≠ .u)

theorem m_plus_consistent :
    M_plus.CoreAxioms .w0 ∧
    M_plus.Asymmetric .w0 ∧
    M_plus.MereoDep := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      { A1 := ⟨.c, trivial, ⟨.w1, trivial, fun h => h⟩⟩
        A2 := by
          intro Y hNE hAll
          refine ⟨fun x => x = .u, fun _ => Iff.rfl, hNE, ?_⟩
          intro y hy
          refine ⟨(hAll y hy).1, ?_⟩
          intro heq
          rw [heq] at hy
          cases (hAll .u hy).2 with
          | intro v hv => cases v <;> exact hv.2 trivial
        A3 := by
          intro w X Y hG
          refine ⟨⟨.u, (hG.1 .u).mpr rfl⟩, ?_, ?_, ?_⟩
          · intro x hx
            have heq : x = .u := (hG.1 x).mp hx
            rw [heq]; cases w <;> exact trivial
          · intro y hy
            exact (hG.2.2 y hy).1
          · intro x hx hy
            have heq : x = .u := (hG.1 x).mp hx
            exact (hG.2.2 x hy).2 heq }
  · intro X Y hGXY hGYX
    cases hGXY.2.1 with
    | intro y hy =>
      have heq : y = .u := (hGYX.1 y).mp hy
      exact (hGXY.2.2 y hy).2 heq
  · intro w x y hPart hEy
    cases hPart with
    | inl hEq => rw [hEq]; exact hEy
    | inr hRest =>
      cases hRest with
      | inl hAC =>
        cases hAC with
        | intro hx hy =>
          rw [hx]
          rw [hy] at hEy
          cases w with
          | w0 => exact trivial
          | w1 => exact False.elim hEy
          | w2 => exact False.elim hEy
      | inr hBC =>
        cases hBC with
        | intro hx hy =>
          rw [hx]
          rw [hy] at hEy
          cases w with
          | w0 => exact trivial
          | w1 => exact False.elim hEy
          | w2 => exact False.elim hEy

-- ============================================================
-- 8. METATHEORY 5: INDEPENDENCE OF MereoDep ("SHIP OF THESEUS" UNIVERSE)
-- Shows that without MereoDep, a necessary ground entity u CAN have a
-- contingent part a, even under CoreAxioms + Asymmetric.
-- ============================================================
inductive D_theseus where | u | a

def E_theseus : W2 → D_theseus → Prop
  | .w0, _  => True
  | .w1, .u => True
  | .w1, .a => False

def M_theseus : Model where
  W    := W2
  R    := fun _ _ => True
  D    := D_theseus
  E    := E_theseus
  Part := fun x y => x = .a ∧ y = .u
  G    := fun w X Y =>
    (∀ x, X x ↔ x = .u) ∧ (∃ y, Y y) ∧ (∀ y, Y y → E_theseus w y ∧ y ≠ .u)

theorem indep_mereodep :
    M_theseus.CoreAxioms .w0 ∧
    M_theseus.Asymmetric .w0 ∧
    (∃ X g0 p, M_theseus.G .w0 X (M_theseus.Cont .w0) ∧
              X g0 ∧ M_theseus.NecEx .w0 g0 ∧
              M_theseus.Part p g0 ∧ M_theseus.Cont .w0 p) ∧
    ¬ M_theseus.MereoDep := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      { A1 := ⟨.a, trivial, ⟨.w1, trivial, fun h => h⟩⟩
        A2 := by
          intro Y hNE hAll
          refine ⟨fun x => x = .u, fun _ => Iff.rfl, hNE, ?_⟩
          intro y hy
          refine ⟨(hAll y hy).1, ?_⟩
          intro heq
          rw [heq] at hy
          cases (hAll .u hy).2 with
          | intro v hv => cases v <;> exact hv.2 trivial
        A3 := by
          intro w X Y hG
          refine ⟨⟨.u, (hG.1 .u).mpr rfl⟩, ?_, ?_, ?_⟩
          · intro x hx
            rw [(hG.1 x).mp hx]; cases w <;> exact trivial
          · intro y hy
            exact (hG.2.2 y hy).1
          · intro x hx hy
            exact (hG.2.2 x hy).2 ((hG.1 x).mp hx) }
  · intro X Y hGXY hGYX
    cases hGXY.2.1 with
    | intro y hy =>
      exact (hGXY.2.2 y hy).2 ((hGYX.1 y).mp hy)
  · refine ⟨fun x => x = .u, .u, .a, ?_, rfl, ?_, ⟨rfl, rfl⟩, ⟨trivial, ⟨.w1, trivial, fun h => h⟩⟩⟩
    · refine ⟨fun _ => Iff.rfl, ⟨.a, trivial, ⟨.w1, trivial, fun h => h⟩⟩, ?_⟩
      intro y hy
      refine ⟨hy.1, ?_⟩
      intro heq
      rw [heq] at hy
      cases hy.2 with
      | intro v hv => cases v <;> exact hv.2 trivial
    · refine ⟨trivial, ?_⟩
      intro v _; cases v <;> exact trivial
  · intro hMereo
    exact hMereo .w1 .a .u ⟨rfl, rfl⟩ trivial

-- ============================================================
-- 9. INDEPENDENCE MODELS FOR A1, A2, A3, +M (full list: independence_summary, §12)
-- ============================================================
def E2 : W2 → Unit → Prop
  | .w0, _ => True
  | .w1, _ => False

-- 9.1 Independence of A1
def M_noA1 : Model where
  W := Unit
  R := fun _ _ => True
  D := Empty
  E := fun _ x => Empty.elim x
  G := fun _ _ _ => False

theorem indep_A1 :
    (∀ Y : M_noA1.D → Prop, (∃ y, Y y) → (∀ y, Y y → M_noA1.Cont () y) → ∃ X, M_noA1.G () X Y) ∧
    (∀ w X Y, M_noA1.G w X Y → (∃ x, X x) ∧ M_noA1.JointEx w X ∧ M_noA1.JointEx w Y ∧ M_noA1.Disjoint X Y) ∧
    ¬ ∃ u, M_noA1.NecEx () u := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ hNE _
    cases hNE with | intro y _ => exact Empty.elim y
  · intro _ _ _ hG
    exact False.elim hG
  · intro ⟨u, _⟩
    exact Empty.elim u

-- 9.2 Independence of A2
def M_noA2 : Model where
  W := W2
  R := fun _ _ => True
  D := Unit
  E := E2
  G := fun _ _ _ => False

theorem indep_A2 :
    (∃ x, M_noA2.Cont .w0 x) ∧
    (∀ w X Y, M_noA2.G w X Y → (∃ x, X x) ∧ M_noA2.JointEx w X ∧ M_noA2.JointEx w Y ∧ M_noA2.Disjoint X Y) ∧
    ¬ ∃ u, M_noA2.NecEx .w0 u := by
  refine ⟨⟨(), trivial, ⟨.w1, trivial, fun h => h⟩⟩, ?_, ?_⟩
  · intro _ _ _ hG
    exact False.elim hG
  · intro ⟨_, hNec⟩
    exact hNec.2 .w1 trivial

-- 9.3 Independence of A3 (isolated failure of Disjoint: self-grounding)
def M_noA3_disj : Model where
  W := W2
  R := fun _ _ => True
  D := Unit
  E := E2
  G := fun w X Y => (∃ x, X x) ∧ (∀ x, X x → E2 w x) ∧ (∀ y, Y y → E2 w y)

theorem indep_A3_disjoint :
    (∃ x, M_noA3_disj.Cont .w0 x) ∧
    (∀ Y : M_noA3_disj.D → Prop, (∃ y, Y y) → (∀ y, Y y → M_noA3_disj.Cont .w0 y) → ∃ X, M_noA3_disj.G .w0 X Y) ∧
    (∀ w X Y, M_noA3_disj.G w X Y →
      (∃ x, X x) ∧ M_noA3_disj.JointEx w X ∧ M_noA3_disj.JointEx w Y) ∧
    ¬ ∃ u, M_noA3_disj.NecEx .w0 u := by
  refine ⟨⟨(), trivial, ⟨.w1, trivial, fun h => h⟩⟩, ?_, fun _ _ _ hG => hG, ?_⟩
  · intro Y hNE hAll
    exact ⟨Y, hNE, fun x hx => (hAll x hx).1, fun y hy => (hAll y hy).1⟩
  · intro ⟨_, hNec⟩
    exact hNec.2 .w1 trivial

-- 9.4 Independence of A3 (isolated failure of non-emptiness: ex nihilo grounding)
def M_noA3_exnihilo : Model where
  W := W2
  R := fun _ _ => True
  D := Unit
  E := E2
  G := fun w X Y => (∀ x, ¬ X x) ∧ (∀ y, Y y → E2 w y)

theorem indep_A3_ex_nihilo :
    (∃ x, M_noA3_exnihilo.Cont .w0 x) ∧
    (∀ Y : M_noA3_exnihilo.D → Prop, (∃ y, Y y) → (∀ y, Y y → M_noA3_exnihilo.Cont .w0 y) → ∃ X, M_noA3_exnihilo.G .w0 X Y) ∧
    (∀ w X Y, M_noA3_exnihilo.G w X Y →
      M_noA3_exnihilo.JointEx w X ∧ M_noA3_exnihilo.JointEx w Y ∧ M_noA3_exnihilo.Disjoint X Y) ∧
    ¬ ∃ u, M_noA3_exnihilo.NecEx .w0 u := by
  refine ⟨⟨(), trivial, ⟨.w1, trivial, fun h => h⟩⟩, ?_, ?_, ?_⟩
  · intro Y _ hAll
    exact ⟨fun _ => False, fun _ h => h, fun y hy => (hAll y hy).1⟩
  · intro w X Y hG
    refine ⟨fun x hx => False.elim (hG.1 x hx), hG.2, fun x hx _ => hG.1 x hx⟩
  · intro ⟨_, hNec⟩
    exact hNec.2 .w1 trivial

-- 9.5 Independence of optional module +M (infinite grounds over Option Nat)
def E_inf : W2 → Option Nat → Prop
  | .w0, _      => True
  | .w1, none   => False
  | .w1, some _ => True

def InfNats (X : Option Nat → Prop) : Prop :=
  (∀ x, X x → x ≠ none) ∧ ∀ k : Nat, ∃ n : Nat, k ≤ n ∧ X (some n)

def M_inf : Model where
  W := W2
  R := fun _ _ => True
  D := Option Nat
  E := E_inf
  G := fun w X Y => InfNats X ∧ (∃ y, Y y) ∧ (∀ y, Y y → E_inf w y ∧ y = none)

theorem indep_irredundant :
    M_inf.CoreAxioms .w0 ∧
    ¬ ∃ X u, M_inf.G .w0 X (M_inf.Cont .w0) ∧ X u ∧
             ¬ M_inf.G .w0 (M_inf.Without X u) (M_inf.Cont .w0) := by
  constructor
  · exact
      { A1 := ⟨none, trivial, ⟨.w1, trivial, fun h => h⟩⟩
        A2 := by
          intro Y hNE hAll
          refine ⟨fun x => x ≠ none, ⟨fun _ h => h, ?_⟩, hNE, ?_⟩
          · intro k
            exact ⟨k, Nat.le.refl, fun h => by cases h⟩
          · intro y hy
            cases y with
            | none => exact ⟨trivial, rfl⟩
            | some n =>
              cases (hAll (some n) hy).2 with
              | intro v hv => cases v <;> exact False.elim (hv.2 trivial)
        A3 := by
          intro w X Y hG
          refine ⟨?_, ?_, ?_, ?_⟩
          · cases hG.1.2 0 with | intro n hn => exact ⟨some n, hn.2⟩
          · intro x hx
            cases x with
            | none => exact False.elim (hG.1.1 none hx rfl)
            | some _ => cases w <;> exact trivial
          · intro y hy
            exact (hG.2.2 y hy).1
          · intro x hx hy
            exact hG.1.1 x hx (hG.2.2 x hy).2 }
  · intro ⟨X, u, hGX, _, hNot⟩
    apply hNot
    refine ⟨⟨fun x hx => hGX.1.1 x hx.1, ?_⟩, hGX.2⟩
    intro k
    cases u with
    | none =>
      cases hGX.1.2 k with
      | intro n hn => exact ⟨n, hn.1, hn.2, fun h => by cases h⟩
    | some m =>
      cases hGX.1.2 (k + (m + 1)) with
      | intro n hn =>
        refine ⟨n, le_trans' (le_add_right' k (m + 1)) hn.1, hn.2, ?_⟩
        intro h
        cases h
        exact not_succ_le_self' m (le_trans' (le_add_left' k (m + 1)) hn.1)

-- ============================================================
-- 10. FRAME CONDITIONS: the core imposes exactly ∃ v, R w0 v ∧ v ≠ w0
-- ============================================================
def singleG {W D : Type} (E : W → D → Prop) (g : D) :
    W → (D → Prop) → (D → Prop) → Prop :=
  fun w X Y => (∀ x, X x ↔ x = g) ∧ (∃ y, Y y) ∧ (∀ y, Y y → E w y ∧ y ≠ g) ∧ E w g

-- Criterio general: un único fundamento g, necesario desde w0, más un
-- contingente, bastan para el núcleo en CUALQUIER marco R. Constructivo.
theorem core_of_singleG (W D : Type) (R : W → W → Prop) (E : W → D → Prop)
    (P : D → D → Prop) (g : D) (w0 : W)
    (hg0 : E w0 g) (hg : ∀ v, R w0 v → E v g)
    (hA1 : ∃ x, E w0 x ∧ ∃ v, R w0 v ∧ ¬ E v x) :
    ({ W := W, R := R, D := D, E := E, G := singleG E g, Part := P } : Model).CoreAxioms w0 := by
  refine ⟨hA1, ?_, ?_⟩
  · intro Y hNE hAll
    refine ⟨fun x => x = g, fun _ => Iff.rfl, hNE, ?_, hg0⟩
    intro y hy
    refine ⟨(hAll y hy).1, ?_⟩
    intro heq
    cases (hAll y hy).2 with
    | intro v hv => exact hv.2 (by rw [heq]; exact hg v hv.1)
  · intro w X Y hG
    refine ⟨⟨g, (hG.1 g).mpr rfl⟩, ?_, fun y hy => (hG.2.2.1 y hy).1, ?_⟩
    · intro x hx
      have hx' : x = g := (hG.1 x).mp hx
      rw [hx']
      exact hG.2.2.2
    · intro x hx hy
      exact (hG.2.2.1 x hy).2 ((hG.1 x).mp hx)

def frameModel (W : Type) (R : W → W → Prop) (D : Type) (E : W → D → Prop)
    (G : W → (D → Prop) → (D → Prop) → Prop) : Model :=
  { W := W, R := R, D := D, E := E, G := G }

-- Caracterización exacta de los marcos que soportan el núcleo. Constructivo.
theorem frame_characterization (W : Type) (R : W → W → Prop) (w0 : W) :
    (∃ (D : Type) (E : W → D → Prop) (G : W → (D → Prop) → (D → Prop) → Prop),
      (frameModel W R D E G).CoreAxioms w0) ↔ ∃ v, R w0 v ∧ v ≠ w0 := by
  constructor
  · intro h
    cases h with
    | intro D h1 =>
      cases h1 with
      | intro E h2 =>
        cases h2 with
        | intro G ax =>
          cases ax.A1 with
          | intro x hx =>
            cases hx.2 with
            | intro v hv =>
              exact ⟨v, hv.1, fun heq => hv.2 (by rw [heq]; exact hx.1)⟩
  · intro h
    cases h with
    | intro v hv =>
      exact ⟨Bool, fun w d => d = true ∨ w = w0,
        singleG (fun w d => d = true ∨ w = w0) true,
        core_of_singleG W Bool R (fun w d => d = true ∨ w = w0) (fun _ _ => False) true w0
          (Or.inl rfl) (fun _ _ => Or.inl rfl)
          ⟨false, Or.inr rfl, v, hv.1, fun hE => hE.elim (fun e => by cases e) hv.2⟩⟩

def R_line : Bool → Bool → Prop := fun a b => a = false ∧ b = true

-- El núcleo no exige reflexividad, simetría ni serialidad.
theorem core_imposes_no_frame_condition :
    (∃ (D : Type) (E : Bool → D → Prop) (G : Bool → (D → Prop) → (D → Prop) → Prop),
      (frameModel Bool R_line D E G).CoreAxioms false) ∧
    ¬ (∀ w, R_line w w) ∧
    ¬ (∀ a b, R_line a b → R_line b a) ∧
    ¬ (∀ w, ∃ v, R_line w v) := by
  refine ⟨(frame_characterization Bool R_line false).mpr
      ⟨true, ⟨rfl, rfl⟩, fun h => by cases h⟩, ?_, ?_, ?_⟩
  · intro h
    cases (h true).1
  · intro h
    cases (h false true ⟨rfl, rfl⟩).1
  · intro h
    cases h true with
    | intro v hv => cases hv.1

-- ============================================================
-- 11. NEW INDEPENDENCE MODELS (+S4, +Univ, +Asym, +NoCGN)
-- ============================================================
inductive Dg where | g | a

def E_ga : W3 → Dg → Prop
  | .w0, _  => True
  | .w1, .g => True
  | _, _    => False

-- R no transitiva: w0→w0, w0→w1, w1→w2.
def R_ns : W3 → W3 → Prop
  | .w0, .w0 => True
  | .w0, .w1 => True
  | .w1, .w2 => True
  | _, _     => False

def M_noS4 : Model where
  W := W3
  R := R_ns
  D := Dg
  E := E_ga
  G := singleG E_ga .g

theorem m_noS4_core : M_noS4.CoreAxioms .w0 :=
  core_of_singleG W3 Dg R_ns E_ga (fun _ _ => False) .g .w0 trivial
    (fun v hv => by cases v <;> first | exact trivial | exact False.elim hv)
    ⟨.a, trivial, .w1, trivial, fun h => h⟩

-- +S4 es independiente: núcleo ∧ ¬Transitive ∧ la conclusión S4 falla.
theorem indep_S4 :
    M_noS4.CoreAxioms .w0 ∧ ¬ M_noS4.Transitive ∧ ¬ M_noS4.S4Conclusion .w0 := by
  refine ⟨m_noS4_core, ?_, ?_⟩
  · intro hT
    exact hT .w0 .w1 .w2 trivial trivial
  · intro h
    cases h with
    | intro X hX =>
      exact (hX.2.2 .g ((hX.1.1 .g).mpr rfl) .w1 trivial).2 .w2 trivial

-- R transitiva pero no universal: w0→w0, w0→w1, w1→w1, w2→w2.
def R_nu : W3 → W3 → Prop
  | .w0, .w0 => True
  | .w0, .w1 => True
  | .w1, .w1 => True
  | .w2, .w2 => True
  | _, _     => False

def M_noUniv : Model where
  W := W3
  R := R_nu
  D := Dg
  E := E_ga
  G := singleG E_ga .g

-- +Univ es independiente (incluso con +S4): ¬UniversalFrom y su conclusión falla.
theorem indep_Univ :
    M_noUniv.CoreAxioms .w0 ∧ M_noUniv.Transitive ∧
    ¬ M_noUniv.UniversalFrom .w0 ∧ ¬ M_noUniv.UnivConclusion .w0 := by
  refine ⟨core_of_singleG W3 Dg R_nu E_ga (fun _ _ => False) .g .w0 trivial
      (fun v hv => by cases v <;> first | exact trivial | exact False.elim hv)
      ⟨.a, trivial, .w1, trivial, fun h => h⟩, ?_, ?_, ?_⟩
  · intro x y z h1 h2
    cases x <;> cases y <;> cases z <;>
      first | exact trivial | exact False.elim h1 | exact False.elim h2
  · intro h
    exact h .w2
  · intro h
    cases h with
    | intro X hX => exact hX.2.2 .g ((hX.1.1 .g).mpr rfl) .w2

-- Modelo "maximal": G = exactamente las condiciones de A3.
inductive Dn where | n1 | n2 | c

def E_n : W2 → Dn → Prop
  | .w0, _  => True
  | .w1, .c => False
  | .w1, _  => True

def G_max {W D : Type} (E : W → D → Prop) : W → (D → Prop) → (D → Prop) → Prop :=
  fun w X Y => (∃ x, X x) ∧ (∀ x, X x → E w x) ∧ (∀ y, Y y → E w y) ∧ (∀ x, X x → ¬ Y x)

def M_max : Model where
  W := W2
  R := fun _ _ => True
  D := Dn
  E := E_n
  G := G_max E_n

theorem m_max_core : M_max.CoreAxioms .w0 :=
  { A1 := ⟨.c, trivial, .w1, trivial, fun h => h⟩
    A2 := by
      intro Y _ hAll
      refine ⟨fun x => x = .n1, ⟨.n1, rfl⟩, fun _ _ => trivial, fun y hy => (hAll y hy).1, ?_⟩
      intro x hx hy
      cases hx
      cases (hAll .n1 hy).2 with
      | intro v hv => cases v <;> exact hv.2 trivial
    A3 := fun _ _ _ hG => hG }

theorem m_max_two_necessaries :
    ∃ x y, M_max.NecEx .w0 x ∧ M_max.NecEx .w0 y ∧ x ≠ y :=
  ⟨.n1, .n2, ⟨trivial, fun v _ => by cases v <;> exact trivial⟩,
    ⟨trivial, fun v _ => by cases v <;> exact trivial⟩, fun h => by cases h⟩

-- +Asym es independiente: {n1} fundamenta {n2} y {n2} fundamenta {n1}, con A3
-- (y por tanto irreflexividad, theorem4) intacto: Asym es estrictamente más fuerte.
theorem indep_Asym : M_max.CoreAxioms .w0 ∧ ¬ M_max.Asymmetric .w0 := by
  refine ⟨m_max_core, ?_⟩
  intro hAsym
  exact hAsym (fun x => x = .n1) (fun x => x = .n2)
    ⟨⟨.n1, rfl⟩, fun _ _ => trivial, fun _ _ => trivial,
      fun x hx hy => by cases hx; cases hy⟩
    ⟨⟨.n2, rfl⟩, fun _ _ => trivial, fun _ _ => trivial,
      fun x hx hy => by cases hx; cases hy⟩

-- NoBrute sin NoCGN no da unicidad: un contingente fundamenta a los necesarios.
theorem noBrute_without_noCGN :
    M_max.CoreAxioms .w0 ∧ M_max.NoBruteNecessaryMultiplicity .w0 ∧
    ¬ M_max.NoContingentGroundsNecessary .w0 ∧
    ∃ x y, M_max.NecEx .w0 x ∧ M_max.NecEx .w0 y ∧ x ≠ y := by
  refine ⟨m_max_core, ?_, ?_, m_max_two_necessaries⟩
  · intro Y _ hAll
    refine ⟨fun x => x = .c, ⟨.c, rfl⟩, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
    intro x hx hy
    cases hx
    exact (hAll .c hy).2 .w1 trivial
  · intro hN
    have hc := hN (fun x => x = .c) (fun x => x = .n1)
      ⟨⟨.c, rfl⟩, fun _ _ => trivial, fun _ _ => trivial,
        fun x hx hy => by cases hx; cases hy⟩
      (fun y hy => by cases hy; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩)
      .c rfl
    exact hc.2 .w1 trivial

-- ============================================================
-- 12. CONSISTENCY AND INDEPENDENCE SUMMARY
-- ============================================================
theorem core_consistent : ∃ (M : Model) (w0 : M.W), M.CoreAxioms w0 :=
  ⟨M3, .w0, m3_core⟩

-- Todas las capas juntas son consistentes (M3).
theorem all_layers_consistent :
    M3.CoreAxioms .w0 ∧ M3.Transitive ∧ M3.UniversalFrom .w0 ∧ M3.Irredundant .w0 ∧
    M3.Asymmetric .w0 ∧ M3.MereoDep ∧
    M3.NoContingentGroundsNecessary .w0 ∧ M3.NoBruteNecessaryMultiplicity .w0 := by
  refine ⟨m3_core, m3_all_layers.1, m3_all_layers.2.1, m3_all_layers.2.2.1, ?_, ?_,
    m3_all_layers.2.2.2.1, m3_all_layers.2.2.2.2⟩
  · intro X Y hXY hYX
    cases hXY.2.1 with
    | intro y hy => exact (hXY.2.2 y hy).2 ((hYX.1 y).mp hy)
  · intro _ _ _ hP _
    exact False.elim hP

theorem indep_A1_strict : ¬ M_noA1.AxA1 () ∧ M_noA1.AxA2 () ∧ M_noA1.AxA3 :=
  ⟨fun h => by cases h with | intro x _ => exact Empty.elim x, indep_A1.1, indep_A1.2.1⟩

theorem indep_A2_strict : M_noA2.AxA1 .w0 ∧ ¬ M_noA2.AxA2 .w0 ∧ M_noA2.AxA3 := by
  refine ⟨indep_A2.1, ?_, indep_A2.2.1⟩
  intro h
  cases h (fun _ => True) ⟨(), trivial⟩ (fun _ _ => ⟨trivial, .w1, trivial, fun f => f⟩) with
  | intro X hX => exact hX

theorem indep_A3_strict :
    M_noA3_disj.AxA1 .w0 ∧ M_noA3_disj.AxA2 .w0 ∧ ¬ M_noA3_disj.AxA3 := by
  refine ⟨indep_A3_disjoint.1, indep_A3_disjoint.2.1, ?_⟩
  intro h
  have hA := h .w0 (fun _ => True) (fun _ => True)
    ⟨⟨(), trivial⟩, fun _ _ => trivial, fun _ _ => trivial⟩
  exact hA.2.2.2 () trivial trivial

theorem indep_irredundant_strict : M_inf.CoreAxioms .w0 ∧ ¬ M_inf.Irredundant .w0 := by
  refine ⟨indep_irredundant.1, ?_⟩
  intro hIrr
  cases indep_irredundant.1.A2 (M_inf.Cont .w0) indep_irredundant.1.A1 (fun _ h => h) with
  | intro X hGX =>
    cases (indep_irredundant.1.A3 .w0 X (M_inf.Cont .w0) hGX).1 with
    | intro x hx =>
      exact indep_irredundant.2 ⟨X, x, hGX, hx,
        hIrr X (M_inf.Cont .w0) hGX (M_inf.Without X x)
          ⟨fun _ h => h.1, ⟨x, hx, fun h => h.2 rfl⟩⟩⟩

-- Cada axioma del núcleo y CADA capa opcional es independiente.
theorem independence_summary :
    (∃ (M : Model) (w0 : M.W), ¬ M.AxA1 w0 ∧ M.AxA2 w0 ∧ M.AxA3) ∧
    (∃ (M : Model) (w0 : M.W), M.AxA1 w0 ∧ ¬ M.AxA2 w0 ∧ M.AxA3) ∧
    (∃ (M : Model) (w0 : M.W), M.AxA1 w0 ∧ M.AxA2 w0 ∧ ¬ M.AxA3) ∧
    (∃ (M : Model) (w0 : M.W), M.CoreAxioms w0 ∧ ¬ M.Transitive ∧ ¬ M.S4Conclusion w0) ∧
    (∃ (M : Model) (w0 : M.W), M.CoreAxioms w0 ∧ M.Transitive ∧
        ¬ M.UniversalFrom w0 ∧ ¬ M.UnivConclusion w0) ∧
    (∃ (M : Model) (w0 : M.W), M.CoreAxioms w0 ∧ ¬ M.Irredundant w0) ∧
    (∃ (M : Model) (w0 : M.W), M.CoreAxioms w0 ∧ ¬ M.Asymmetric w0) ∧
    (∃ (M : Model) (w0 : M.W), M.CoreAxioms w0 ∧ ¬ M.MereoDep) ∧
    (∃ (M : Model) (w0 : M.W), M.CoreAxioms w0 ∧ M.NoBruteNecessaryMultiplicity w0 ∧
        ¬ M.NoContingentGroundsNecessary w0) ∧
    (∃ (M : Model) (w0 : M.W), M.CoreAxioms w0 ∧ M.NoContingentGroundsNecessary w0 ∧
        ¬ M.NoBruteNecessaryMultiplicity w0) :=
  ⟨⟨M_noA1, (), indep_A1_strict⟩,
   ⟨M_noA2, .w0, indep_A2_strict⟩,
   ⟨M_noA3_disj, .w0, indep_A3_strict⟩,
   ⟨M_noS4, .w0, indep_S4⟩,
   ⟨M_noUniv, .w0, indep_Univ⟩,
   ⟨M_inf, .w0, indep_irredundant_strict⟩,
   ⟨M_max, .w0, indep_Asym⟩,
   ⟨M_theseus, .w0, indep_mereodep.1, indep_mereodep.2.2.2⟩,
   ⟨M_max, .w0, m_max_core, noBrute_without_noCGN.2.1, noBrute_without_noCGN.2.2.1⟩,
   ⟨M_poly, .w0, noCGN_without_noBrute.1, noCGN_without_noBrute.2.1,
     noCGN_without_noBrute.2.2.1⟩⟩

-- ============================================================
-- 13. TABLA `#print axioms` (Lean 4.36.0, generada al compilar este archivo)
--   propext sólo = extensionalidad proposicional, no tercero excluido.
--   CLÁSICO = usa Classical.choice (vía Classical.byContradiction).
-- ============================================================
--   (private) le_trans'                                  CONSTRUCTIVO (0 axiomas)
--   (private) succ_le_succ'                              CONSTRUCTIVO (0 axiomas)
--   (private) zero_le'                                   CONSTRUCTIVO (0 axiomas)
--   (private) le_add_right'                              CONSTRUCTIVO (0 axiomas)
--   (private) le_add_left'                               CONSTRUCTIVO (0 axiomas)
--   (private) le_of_succ_le_succ'                        propext (no clásico)
--   (private) not_succ_le_self'                          propext (no clásico)
--   Model.lemma1_joint_contingency                       CONSTRUCTIVO (0 axiomas)
--   Model.theorem1a_constructive_ground                  CONSTRUCTIVO (0 axiomas)
--   Model.theorem1b_pure_necessary_ground                CLÁSICO: propext, Classical.choice, Quot.sound
--   Model.theorem2a_no_necessitating_grounding           CLÁSICO: propext, Classical.choice, Quot.sound
--   Model.theorem2b_total_necessary_underdetermination   CLÁSICO: propext, Classical.choice, Quot.sound
--   Model.theorem2c_indeterministic_power                CLÁSICO: propext, Classical.choice, Quot.sound
--   Model.theorem4_irreflexive_grounding                 CONSTRUCTIVO (0 axiomas)
--   Model.layer_s4_stable_necessity                      CLÁSICO: propext, Classical.choice, Quot.sound
--   Model.layer_universal_metaphysical_necessity         CLÁSICO: propext, Classical.choice, Quot.sound
--   Model.layer_irredundant_indispensability             CLÁSICO: propext, Classical.choice, Quot.sound
--   Model.lemma_mereo_closure                            CONSTRUCTIVO (0 axiomas)
--   Model.layer_mereologically_pure_ground               CLÁSICO: propext, Classical.choice, Quot.sound
--   Model.theorem3_no_contingent_parts                   CONSTRUCTIVO (0 axiomas)
--   Model.mereoDep_star                                  CONSTRUCTIVO (0 axiomas)
--   Model.contingency_propagates_up                      CONSTRUCTIVO (0 axiomas)
--   Model.layer_mereo_closure_stable                     CLÁSICO: propext, Classical.choice, Quot.sound
--   Model.layer_derived_global_uniqueness                CLÁSICO: propext, Classical.choice, Quot.sound
--   Model.core_A3_weak                                   CONSTRUCTIVO (0 axiomas)
--   Model.noBrute_iff_atMostOneNecessary                 CONSTRUCTIVO (0 axiomas)
--   Model.at_most_one_necessary                          CONSTRUCTIVO (0 axiomas)
--   Model.coreAxioms_iff                                 CONSTRUCTIVO (0 axiomas)
--   m3_core                                              CONSTRUCTIVO (0 axiomas)
--   m3_all_layers                                        CONSTRUCTIVO (0 axiomas)
--   m3_no_empty_world                                    CONSTRUCTIVO (0 axiomas)
--   m3_subtraction_fails                                 CONSTRUCTIVO (0 axiomas)
--   m_poly_non_uniqueness                                CONSTRUCTIVO (0 axiomas)
--   m_poly_not_noBrute                                   CONSTRUCTIVO (0 axiomas)
--   noCGN_without_noBrute                                CONSTRUCTIVO (0 axiomas)
--   m_hume_separation                                    propext (no clásico)
--   m_plus_consistent                                    CONSTRUCTIVO (0 axiomas)
--   indep_mereodep                                       CONSTRUCTIVO (0 axiomas)
--   indep_A1                                             CONSTRUCTIVO (0 axiomas)
--   indep_A2                                             CONSTRUCTIVO (0 axiomas)
--   indep_A3_disjoint                                    CONSTRUCTIVO (0 axiomas)
--   indep_A3_ex_nihilo                                   CONSTRUCTIVO (0 axiomas)
--   indep_irredundant                                    propext (no clásico)
--   core_of_singleG                                      CONSTRUCTIVO (0 axiomas)
--   frame_characterization                               CONSTRUCTIVO (0 axiomas)
--   core_imposes_no_frame_condition                      CONSTRUCTIVO (0 axiomas)
--   m_noS4_core                                          propext (no clásico)
--   indep_S4                                             propext (no clásico)
--   indep_Univ                                           propext (no clásico)
--   m_max_core                                           propext (no clásico)
--   m_max_two_necessaries                                propext (no clásico)
--   indep_Asym                                           propext (no clásico)
--   noBrute_without_noCGN                                propext (no clásico)
--   core_consistent                                      CONSTRUCTIVO (0 axiomas)
--   all_layers_consistent                                CONSTRUCTIVO (0 axiomas)
--   indep_A1_strict                                      CONSTRUCTIVO (0 axiomas)
--   indep_A2_strict                                      CONSTRUCTIVO (0 axiomas)
--   indep_A3_strict                                      CONSTRUCTIVO (0 axiomas)
--   indep_irredundant_strict                             propext (no clásico)
--   independence_summary                                 propext (no clásico)

-- ############################################################
-- F*+ v3 — EXTENSIONES (sobre v2, todo lo anterior se conserva)
-- ############################################################

-- ============================================================
-- 14. REVERSE MATH: "existe un necesario" ⇔ eliminación de doble negación
-- ============================================================
-- Modelo paramétrico en P: dos mundos (false = w0, true = w1), R: w0 → w1.
-- Dominio Bool: true = contingente c, false = candidato g, que existe en w1 sii P.
def E_dne (P : Prop) : Bool → Bool → Prop :=
  fun w d => (d = false → w = true → P) ∧ (d = true → w = false)

def G_dne (P : Prop) : Bool → (Bool → Prop) → (Bool → Prop) → Prop :=
  fun w X Y => (∀ x, X x ↔ x = false) ∧ (∃ y, Y y) ∧
    (∀ y, Y y → E_dne P w y ∧ y ≠ false) ∧ E_dne P w false

def M_dne (P : Prop) : Model where
  W := Bool
  R := fun a b => a = false ∧ b = true
  D := Bool
  E := E_dne P
  G := G_dne P

theorem e_dne_c0 (P : Prop) : E_dne P false true := ⟨(fun h => by cases h), fun _ => rfl⟩
theorem e_dne_not_c1 (P : Prop) : ¬ E_dne P true true := fun h => by cases (h.2 rfl)
theorem e_dne_g0 (P : Prop) : E_dne P false false :=
  ⟨(fun _ h => by cases h), (fun h => by cases h)⟩
theorem e_dne_g1 (P : Prop) (p : P) : E_dne P true false :=
  ⟨fun _ _ => p, fun h => by cases h⟩

-- Con sólo ¬¬P (no P) el núcleo vale en M_dne P. Sin axiomas.
theorem m_dne_core (P : Prop) (hnn : ¬¬P) : (M_dne P).CoreAxioms false := by
  have hA1 : (M_dne P).Cont false true :=
    ⟨e_dne_c0 P, true, ⟨rfl, rfl⟩, e_dne_not_c1 P⟩
  refine ⟨⟨true, hA1⟩, ?_, ?_⟩
  · intro Y hNE hAll
    refine ⟨fun x => x = false, fun _ => Iff.rfl, hNE, ?_, e_dne_g0 P⟩
    intro y hy
    refine ⟨(hAll y hy).1, ?_⟩
    intro heq
    cases heq
    cases (hAll false hy).2 with
    | intro v hv =>
      cases hv.1.2
      exact hnn (fun p => hv.2 (e_dne_g1 P p))
  · intro w X Y hG
    refine ⟨⟨false, (hG.1 false).mpr rfl⟩, ?_, fun y hy => (hG.2.2.1 y hy).1, ?_⟩
    · intro x hx
      have hx' : x = false := (hG.1 x).mp hx
      cases hx'
      exact hG.2.2.2
    · intro x hx hy
      exact (hG.2.2.1 x hy).2 ((hG.1 x).mp hx)

-- JOYA: el Teorema 1b (existencia de un necesario a partir del núcleo, en
-- todo modelo) es EQUIVALENTE a la eliminación de doble negación (≡ LEM).
-- Ambas direcciones sin axiomas.
theorem nec_existence_iff_dne :
    (∀ (M : Model) (w0 : M.W), M.CoreAxioms w0 → ∃ z, M.NecEx w0 z) ↔
    (∀ P : Prop, ¬¬P → P) := by
  constructor
  · intro h P hnn
    cases h (M_dne P) false (m_dne_core P hnn) with
    | intro z hz =>
      have hE := hz.2 true ⟨rfl, rfl⟩
      cases z with
      | false => exact hE.1 rfl rfl
      | true => cases (hE.2 rfl)
  · intro dne M w0 ax
    cases Model.theorem1a_constructive_ground M w0 ax with
    | intro X hX =>
      cases hX.2.1 with
      | intro u hu =>
        exact ⟨u, (hX.2.2.1 u hu).1, fun v hRv => dne _ ((hX.2.2.1 u hu).2 v hRv)⟩

-- Corolario: 1b fuerte (con NecEx) ⇔ DNE. 1a (NecExConstructive) es, por tanto,
-- el contenido constructivo máximo de esa forma: lo que 1b añade es exactamente DNE.
theorem theorem1b_iff_dne :
    (∀ (M : Model) (w0 : M.W), M.CoreAxioms w0 →
        ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ u, X u) ∧ (∀ u, X u → M.NecEx w0 u) ∧
             M.Disjoint X (M.Cont w0)) ↔
    (∀ P : Prop, ¬¬P → P) := by
  constructor
  · intro h
    apply nec_existence_iff_dne.mp
    intro M w0 ax
    cases h M w0 ax with
    | intro X hX =>
      cases hX.2.1 with
      | intro u hu => exact ⟨u, hX.2.2.1 u hu⟩
  · intro dne M w0 ax
    cases Model.theorem1a_constructive_ground M w0 ax with
    | intro X hX =>
      exact ⟨X, hX.1, hX.2.1,
        fun u hu => ⟨(hX.2.2.1 u hu).1, fun v hRv => dne _ ((hX.2.2.1 u hu).2 v hRv)⟩,
        hX.2.2.2⟩

-- Anti-Spinoza constructivo. OJO (honestidad): `¬ NecessitatingGrounding` en su
-- forma original pide pasar de (∀ u∈X, ¬¬E v u) a ¬¬(∀ u∈X, E v u): eso es la
-- "double negation shift", no demostrable constructivamente en general para X
-- infinito. Se prueba sin axiomas la variante estable bajo ¬¬, que es implicada
-- por la original (`necGrounding_implies_dn`), así que ¬dn es más débil que ¬orig.
def NecessitatingGroundingDN (M : Model) (w0 : M.W) : Prop :=
  ∀ X Y, M.G w0 X Y → ∀ v, M.R w0 v → (∀ x, X x → ¬¬ M.E v x) → M.JointEx v Y

theorem necGrounding_implies_dn (M : Model) (w0 : M.W) :
    M.NecessitatingGrounding w0 →
    (∀ v X, (∀ x, X x → ¬¬ M.E v x) → M.JointEx v X) → NecessitatingGroundingDN M w0 :=
  fun hN hShift X Y hG v hRv hX => hN X Y hG v hRv (hShift v X hX)

theorem theorem2a_constructive (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ¬ NecessitatingGroundingDN M w0 := by
  intro hN
  cases Model.theorem1a_constructive_ground M w0 ax with
  | intro X hX =>
    cases ax.A1 with
    | intro a ha =>
      cases ha.2 with
      | intro v hv =>
        exact hv.2 (hN X (M.Cont w0) hX.1 v hv.1
          (fun x hx => (hX.2.2.1 x hx).2 v hv.1) a ha)

-- ============================================================
-- 15. CANTOR–FINE: reificación de pluralidades vs. estratificación
-- ============================================================
-- (a) Cantor/Russell–Myhill: NINGÚN dominio admite una inyección
--     (D → Prop) → D. Sin axiomas. No hace falta ningún principio de fundamentación.
theorem cantor_no_reification (D : Type) (reify : (D → Prop) → D)
    (hinj : ∀ X Y, reify X = reify Y → X = Y) : False := by
  let Z : D → Prop := fun d => ∃ X, reify X = d ∧ ¬ X d
  have hnZ : ¬ Z (reify Z) := fun hz => by
    have hz' := hz
    cases hz with
    | intro X hX =>
      have hXZ : X = Z := hinj X Z hX.1
      have h2 := hX.2
      rw [hXZ] at h2
      exact h2 hz'
  exact hnZ ⟨Z, rfl, hnZ⟩

-- (b) Puzzle de Fine en su forma de fundamentación: si cada pluralidad no vacía
--     fundamenta (en w0) el "hecho" reify X, A3 (disyunción) es inconsistente
--     con un dominio habitado. Basta la pluralidad universal; NO requiere
--     inyectividad. Hipótesis exactas: AxA3, el principio de hechos, D habitado.
theorem fine_fact_grounding_inconsistent (M : Model) (w0 : M.W)
    (reify : (M.D → Prop) → M.D) (hA3 : M.AxA3)
    (hFacts : ∀ X : M.D → Prop, (∃ x, X x) → M.G w0 X (fun z => z = reify X))
    (d : M.D) : False := by
  have hG := hFacts (fun _ => True) ⟨d, trivial⟩
  exact (hA3 w0 _ _ hG).2.2.2 (reify fun _ => True) trivial rfl

-- (c) Núcleo + cualquier reificación inyectiva: inconsistente (por (a), el
--     núcleo no juega ningún papel: el culpable es la reificación).
theorem core_plus_reify_inconsistent (M : Model) (w0 : M.W) (_ax : M.CoreAxioms w0)
    (reify : (M.D → Prop) → M.D) (hinj : ∀ X Y, reify X = reify Y → X = Y) : False :=
  cantor_no_reification M.D reify hinj

-- (d) Frontera positiva (estratificación): G toma PLURALIDADES (predicados
--     sobre D) como argumentos y nunca las convierte en elementos de D. Por eso
--     el núcleo tiene modelos con dominio tan grande como cualquier tipo T
--     (inyección T → D), y por (a) jamás con D ⊇ (D → Prop).
theorem core_models_of_every_size (T : Type) :
    ∃ (M : Model) (w0 : M.W), M.CoreAxioms w0 ∧
      ∃ f : T → M.D, ∀ a b, f a = f b → a = b := by
  refine ⟨frameModel Bool R_line (Option (Option T))
      (fun w d => d ≠ some none ∨ w = false)
      (singleG (fun w d => d ≠ some none ∨ w = false) none), false, ?_,
      fun t => some (some t), ?_⟩
  · exact core_of_singleG Bool (Option (Option T)) R_line
      (fun w d => d ≠ some none ∨ w = false) (fun _ _ => False) none false
      (Or.inl fun h => by cases h) (fun _ _ => Or.inl fun h => by cases h)
      ⟨some none, Or.inr rfl, true, ⟨rfl, rfl⟩,
        fun h => h.elim (fun hne => hne rfl) (fun e => by cases e)⟩
  · intro a b h
    cases h
    rfl

-- ============================================================
-- 16. PSR FINITO NO BASTA (M_FinHume)
-- ============================================================
def listSum : List Nat → Nat
  | [] => 0
  | a :: l => a + listSum l

theorem mem_le_listSum : ∀ (l : List Nat) (y : Nat), y ∈ l → y ≤ listSum l
  | [], _, h => by cases h
  | a :: l, y, h => by
    cases h with
    | head => exact le_add_right' a (listSum l)
    | tail _ h' => exact le_trans' (mem_le_listSum l y h') (le_add_left' a (listSum l))

-- PSR finito: toda pluralidad FINITA (miembros de una lista no vacía) de
-- contingentes tiene fundamento en w0.
def PSR_fin (M : Model) (w0 : M.W) : Prop :=
  ∀ l : List M.D, (∃ y, y ∈ l) → (∀ y, y ∈ l → M.Cont w0 y) → ∃ X, M.G w0 X (fun y => y ∈ l)

-- Fundamento de la lista l: {suma(l) + 1}, mayor que todos sus miembros.
def M_FinHume : Model where
  W := W2
  R := fun _ _ => True
  D := Nat
  E := E_hume
  G := fun w X Y => w = .w0 ∧ ∃ l : List Nat, (∃ y, y ∈ l) ∧ (∀ y, Y y ↔ y ∈ l) ∧
    (∀ x, X x ↔ x = listSum l + 1)

theorem fin_psr_not_enough :
    PSR_fin M_FinHume .w0 ∧ M_FinHume.AxA1 .w0 ∧ M_FinHume.AxA3 ∧
    (¬ ∃ z, M_FinHume.NecEx .w0 z) ∧ ¬ M_FinHume.AxA2 .w0 := by
  refine ⟨?_, ⟨(0 : Nat), trivial, .w1, trivial, fun h => h⟩, ?_, ?_, ?_⟩
  · intro l hne _
    exact ⟨fun x => x = listSum l + 1, rfl, l, hne, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · intro w X Y hG
    cases hG with
    | intro hw hrest =>
      cases hw
      cases hrest with
      | intro l hl =>
        refine ⟨⟨listSum l + 1, (hl.2.2 _).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
        intro x hx hy
        have h1 := (hl.2.2 x).mp hx
        have h2 := mem_le_listSum l x ((hl.2.1 x).mp hy)
        rw [h1] at h2
        exact not_succ_le_self' _ h2
  · intro h
    cases h with
    | intro z hz => exact hz.2 .w1 trivial
  · intro hA2
    cases hA2 (fun _ => True) ⟨(0 : Nat), trivial⟩
        (fun _ _ => ⟨trivial, .w1, trivial, fun h => h⟩) with
    | intro X hG =>
      cases hG.2 with
      | intro l hl =>
        have hm := (hl.2.1 (listSum l + 1)).mp trivial
        exact not_succ_le_self' _ (mem_le_listSum l _ hm)

-- ============================================================
-- 17. DOS CAMINOS: buena fundación + PSR singular  vs.  PSR plural (A2)
-- ============================================================
-- SG x y := "x fundamenta singularmente a y" (relación arbitraria sobre D).
-- PSR singular: todo contingente en w0 tiene un fundamento singular existente en w0.
def PSR_sing (M : Model) (w0 : M.W) (SG : M.D → M.D → Prop) : Prop :=
  ∀ y, M.Cont w0 y → ∃ x, SG x y ∧ M.E w0 x

-- (a) Buena fundación de SG + PSR_sing + algo existente ⇒ ¬¬(existe un ser
-- existente y constructivamente necesario). Sin axiomas, por inducción en Acc.
-- No usa G, ni A2, ni A3. OJO: no dice que ese ser fundamente nada.
theorem wf_path_constructive (M : Model) (w0 : M.W) (SG : M.D → M.D → Prop)
    (hWF : WellFounded SG) (hPSR : PSR_sing M w0 SG) (hInh : ∃ y, M.E w0 y) :
    ¬¬ ∃ x, M.E w0 x ∧ M.NecExConstructive w0 x := by
  intro hNo
  have key : ∀ y, Acc SG y → M.E w0 y → False := by
    intro y hacc
    induction hacc with
    | intro y _ ih =>
      intro hEy
      apply hNo
      refine ⟨y, hEy, hEy, fun v hRv hNotE => ?_⟩
      cases hPSR y ⟨hEy, v, hRv, hNotE⟩ with
      | intro x hx => exact ih x hx.1 hx.2
  cases hInh with
  | intro y hy => exact key y (hWF.apply y) hy

-- Versión clásica: existe un necesario (fuerte).
theorem wf_path_classical (M : Model) (w0 : M.W) (SG : M.D → M.D → Prop)
    (hWF : WellFounded SG) (hPSR : PSR_sing M w0 SG) (hInh : ∃ y, M.E w0 y) :
    ∃ x, M.NecEx w0 x :=
  Classical.byContradiction fun hNo =>
    wf_path_constructive M w0 SG hWF hPSR hInh fun ⟨x, hx⟩ =>
      hNo ⟨x, hx.2.1, fun v hRv => Classical.byContradiction (hx.2.2 v hRv)⟩

-- El camino WF no necesita A2: modelo con WF + PSR_sing + A1 + A3, ¬A2 y un necesario.
def E_wf : W2 → Nat → Prop
  | .w0, _ => True
  | .w1, n => n = 0

def M_wf : Model where
  W := W2
  R := fun _ _ => True
  D := Nat
  E := E_wf
  G := fun _ _ _ => False

def SG_wf (x y : Nat) : Prop := x = 0 ∧ y ≠ 0

theorem wf_path_without_A2 :
    WellFounded SG_wf ∧ PSR_sing M_wf .w0 SG_wf ∧ M_wf.AxA1 .w0 ∧ M_wf.AxA3 ∧
    ¬ M_wf.AxA2 .w0 ∧ ∃ z, M_wf.NecEx .w0 z := by
  have acc0 : Acc SG_wf 0 := Acc.intro 0 (fun _ hx => absurd rfl hx.2)
  refine ⟨WellFounded.intro (fun y => Acc.intro y (fun x hx => by cases hx.1; exact acc0)),
    ?_, ⟨(1 : Nat), trivial, .w1, trivial, (fun h => by cases h)⟩,
    fun _ _ _ h => False.elim h, ?_, ⟨(0 : Nat), trivial, fun v _ => ?_⟩⟩
  · intro y hy
    refine ⟨(0 : Nat), ⟨rfl, ?_⟩, trivial⟩
    intro h
    cases h
    cases hy.2 with
    | intro v hv =>
      cases v
      · exact hv.2 trivial
      · exact hv.2 rfl
  · intro h
    cases h (fun y : Nat => y = 1) ⟨(1 : Nat), rfl⟩
        (fun y hy => by cases hy; exact ⟨trivial, .w1, trivial, (fun h => by cases h)⟩) with
    | intro X hX => exact hX
  · cases v
    · exact trivial
    · exact rfl

-- (b) El núcleo NO implica buena fundación: en M_HumeU vale el núcleo y la
-- relación de fundamentación singular inducida por G tiene una cadena
-- descendente infinita de contingentes (some n ← some (n+1) ← ...).
def inducedSG (M : Model) (w0 : M.W) (x y : M.D) : Prop :=
  ∃ X Y, M.G w0 X Y ∧ X x ∧ Y y

def E_hu : W2 → Option Nat → Prop
  | .w0, _ => True
  | .w1, none => True
  | .w1, some _ => False

def M_HumeU : Model where
  W := W2
  R := fun _ _ => True
  D := Option Nat
  E := E_hu
  G := fun w X Y => w = .w0 ∧
    (((∀ x, X x ↔ x = none) ∧ (∃ y, Y y) ∧ (∀ y, Y y → y ≠ none)) ∨
     (∃ n : Nat, (∀ x, X x ↔ x = some (n + 1)) ∧ (∀ y, Y y ↔ y = some n)))

theorem m_humeU_core : M_HumeU.CoreAxioms .w0 := by
  refine ⟨⟨some 0, trivial, .w1, trivial, fun h => h⟩, ?_, ?_⟩
  · intro Y hNE hAll
    refine ⟨fun x => x = none, rfl, Or.inl ⟨fun _ => Iff.rfl, hNE, ?_⟩⟩
    intro y hy heq
    cases heq
    cases (hAll none hy).2 with
    | intro v hv => cases v <;> exact hv.2 trivial
  · intro w X Y hG
    cases hG with
    | intro hw hrest =>
      cases hw
      cases hrest with
      | inl h =>
        exact ⟨⟨none, (h.1 none).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial,
          fun x hx hy => h.2.2 x hy ((h.1 x).mp hx)⟩
      | inr h =>
        cases h with
        | intro n hn =>
          refine ⟨⟨some (n + 1), (hn.1 _).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
          intro x hx hy
          have h1 := (hn.1 x).mp hx
          have h2 := (hn.2 x).mp hy
          rw [h1] at h2
          have h3 : n + 1 = n := Option.some.inj h2
          exact not_succ_le_self' n (by rw [h3]; exact Nat.le.refl)

theorem core_not_wellfounded :
    M_HumeU.CoreAxioms .w0 ∧ ¬ WellFounded (inducedSG M_HumeU .w0) ∧
    (∀ n : Nat, M_HumeU.Cont .w0 (some n) ∧ inducedSG M_HumeU .w0 (some (n + 1)) (some n)) := by
  have step : ∀ n : Nat, inducedSG M_HumeU .w0 (some (n + 1)) (some n) := fun n =>
    ⟨fun x => x = some (n + 1), fun y => y = some n,
      ⟨rfl, Or.inr ⟨n, fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩, rfl, rfl⟩
  have key : ∀ a, Acc (inducedSG M_HumeU .w0) a → ∀ n : Nat, a = some n → False := by
    intro a hacc
    induction hacc with
    | intro a _ ih =>
      intro n han
      cases han
      exact ih (some (n + 1)) (step n) (n + 1) rfl
  refine ⟨m_humeU_core, fun hWF => key (some 0) (hWF.apply _) 0 rfl, ?_⟩
  intro n
  exact ⟨⟨trivial, .w1, trivial, fun h => h⟩, step n⟩

-- ============================================================
-- 18. PSR DÉBIL (PRUSS): "posiblemente fundamentado"
-- ============================================================
-- Definición: toda pluralidad no vacía de contingentes en w está fundamentada
-- en ALGÚN mundo accesible desde w.
def WeakA2 (M : Model) (w : M.W) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w y) → ∃ v, M.R w v ∧ ∃ X, M.G v X Y

-- Mundos y dominio Nat; en el mundo w existen 1..w; R universal (S5).
def M_Pruss : Model where
  W := Nat
  R := fun _ _ => True
  D := Nat
  E := fun w d => 1 ≤ d ∧ d ≤ w
  G := fun v X Y => (∀ x, X x ↔ x = v) ∧ (∃ y, Y y) ∧ (∀ y, Y y → 1 ≤ y ∧ y < v) ∧ 1 ≤ v

theorem m_pruss_A3 : ∀ (v : Nat) (X Y : Nat → Prop), M_Pruss.G v X Y →
    (∃ x, X x) ∧ M_Pruss.JointEx v X ∧ M_Pruss.JointEx v Y ∧ M_Pruss.Disjoint X Y := by
  intro v X Y hG
  refine ⟨⟨v, (hG.1 v).mpr rfl⟩, ?_, ?_, ?_⟩
  · intro x hx
    have h := (hG.1 x).mp hx
    rw [h]
    exact ⟨hG.2.2.2, Nat.le_refl v⟩
  · intro y hy
    exact ⟨(hG.2.2.1 y hy).1, Nat.le_of_lt (hG.2.2.1 y hy).2⟩
  · intro x hx hy
    have h1 := (hG.1 x).mp hx
    have h2 := (hG.2.2.1 x hy).2
    rw [h1] at h2
    exact Nat.lt_irrefl v h2

-- RESULTADO NEGATIVO (la afirmación "en S5 el PSR débil recupera un necesario"
-- es FALSA con esta definición): R es de equivalencia (S5, luego también S4),
-- WeakA2 vale en TODO mundo, A3 global, A1 en w=1, no hay necesario en ningún
-- mundo y A2 falla en w=1.
theorem pruss_S5_countermodel :
    (∀ w, M_Pruss.R w w) ∧ (∀ a b, M_Pruss.R a b → M_Pruss.R b a) ∧ M_Pruss.Transitive ∧
    (∀ w : Nat, WeakA2 M_Pruss w) ∧ M_Pruss.AxA3 ∧ M_Pruss.AxA1 (1 : Nat) ∧
    (∀ w : Nat, ¬ ∃ z, M_Pruss.NecEx w z) ∧ ¬ M_Pruss.AxA2 (1 : Nat) := by
  refine ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro w Y hNE hAll
    refine ⟨w + 1, trivial, fun x => x = w + 1, fun _ => Iff.rfl, hNE, ?_,
      Nat.succ_le_succ (Nat.zero_le w)⟩
    intro y hy
    have h := (hAll y hy).1
    exact ⟨h.1, Nat.lt_succ_of_le h.2⟩
  · exact m_pruss_A3
  · exact ⟨(1 : Nat), ⟨Nat.le_refl 1, Nat.le_refl 1⟩, (0 : Nat), trivial,
      fun h => Nat.not_succ_le_zero 0 h.2⟩
  · intro w h
    cases h with
    | intro z hz =>
      have h0 := hz.2 (0 : Nat) trivial
      exact Nat.not_succ_le_zero 0 (Nat.le_trans h0.1 h0.2)
  · intro h
    cases h (fun y : Nat => y = 1) ⟨(1 : Nat), rfl⟩
        (fun y hy => by
          cases hy
          exact ⟨⟨Nat.le_refl 1, Nat.le_refl 1⟩, (0 : Nat), trivial,
            fun h => Nat.not_succ_le_zero 0 h.2⟩) with
    | intro X hG => exact Nat.lt_irrefl 1 (hG.2.2.1 (1 : Nat) rfl).2

-- Lo que SÍ falta para pasar del PSR débil al fuerte: un principio de
-- transferencia (si Y, contingente en w0, está fundamentado en v, lo está en w0).
-- Con él, WeakA2 ⇒ A2 de inmediato. El contramodelo muestra que S5 no lo da.
theorem weakA2_transfer_gives_A2 (M : Model) (w0 : M.W) (hW : WeakA2 M w0)
    (hT : ∀ v X Y, M.R w0 v → M.G v X Y → (∀ y, Y y → M.Cont w0 y) → M.G w0 X Y) :
    M.AxA2 w0 := by
  intro Y hNE hAll
  cases hW Y hNE hAll with
  | intro v hv =>
    cases hv.2 with
    | intro X hX => exact ⟨X, hT v X Y hv.1 hX hAll⟩

-- ============================================================
-- 19. SUBMODELO GENERADO (un paso) Y PRODUCTOS
-- ============================================================
-- Restricción de W a {w0} ∪ sucesores R de w0.
def genSub (M : Model) (w0 : M.W) : Model where
  W := {w : M.W // w = w0 ∨ M.R w0 w}
  R := fun a b => M.R a.1 b.1
  D := M.D
  E := fun w d => M.E w.1 d
  G := fun w X Y => M.G w.1 X Y
  Part := M.Part

def genRoot (M : Model) (w0 : M.W) : (genSub M w0).W := ⟨w0, Or.inl rfl⟩

def A3At (M : Model) (w : M.W) : Prop :=
  ∀ X Y, M.G w X Y → (∃ x, X x) ∧ M.JointEx w X ∧ M.JointEx w Y ∧ M.Disjoint X Y

theorem genSub_cont_iff (M : Model) (w0 : M.W) (x : M.D) :
    (genSub M w0).Cont (genRoot M w0) x ↔ M.Cont w0 x := by
  constructor
  · intro h
    cases h.2 with
    | intro v hv => exact ⟨h.1, v.1, hv.1, hv.2⟩
  · intro h
    cases h.2 with
    | intro v hv => exact ⟨h.1, ⟨v, Or.inr hv.1⟩, hv.1, hv.2⟩

-- Preservación Y reflexión exactas: el núcleo en el submodelo generado ⇔
-- A1 y A2 en w0 del original + A3 sólo en w0 y sus sucesores. Constructivo.
-- (A3 en mundos no accesibles es irrelevante: el núcleo es "local".)
theorem genSub_core_iff (M : Model) (w0 : M.W) :
    (genSub M w0).CoreAxioms (genRoot M w0) ↔
    M.AxA1 w0 ∧ M.AxA2 w0 ∧ ∀ w, (w = w0 ∨ M.R w0 w) → A3At M w := by
  constructor
  · intro ax
    refine ⟨?_, ?_, ?_⟩
    · cases ax.A1 with
      | intro x hx => exact ⟨x, (genSub_cont_iff M w0 x).mp hx⟩
    · intro Y hNE hAll
      exact ax.A2 Y hNE (fun y hy => (genSub_cont_iff M w0 y).mpr (hAll y hy))
    · intro w hw X Y hG
      exact ax.A3 ⟨w, hw⟩ X Y hG
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · cases h.1 with
      | intro x hx => exact ⟨x, (genSub_cont_iff M w0 x).mpr hx⟩
    · intro Y hNE hAll
      exact h.2.1 Y hNE (fun y hy => (genSub_cont_iff M w0 y).mp (hAll y hy))
    · intro w X Y hG
      exact h.2.2 w.1 w.2 X Y hG

theorem genSub_preserves_core (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    (genSub M w0).CoreAxioms (genRoot M w0) :=
  (genSub_core_iff M w0).mpr ⟨ax.A1, ax.A2, fun w _ => ax.A3 w⟩

-- Producto: W = W1 × W2, R por componentes, D = D1 ⊕ D2 (unión disjunta).
-- Una pluralidad mixta se fundamenta componente a componente.
def prodModel (M1 M2 : Model) : Model where
  W := M1.W × M2.W
  R := fun a b => M1.R a.1 b.1 ∧ M2.R a.2 b.2
  D := M1.D ⊕ M2.D
  E := fun w d => Sum.elim (M1.E w.1) (M2.E w.2) d
  G := fun w X Y =>
    (∃ y, Y y) ∧
    (∀ a, X (Sum.inl a) → ∃ b, Y (Sum.inl b)) ∧
    ((∃ b, Y (Sum.inl b)) → M1.G w.1 (fun a => X (Sum.inl a)) (fun a => Y (Sum.inl a))) ∧
    (∀ a, X (Sum.inr a) → ∃ b, Y (Sum.inr b)) ∧
    ((∃ b, Y (Sum.inr b)) → M2.G w.2 (fun a => X (Sum.inr a)) (fun a => Y (Sum.inr a)))

-- El producto preserva el núcleo. A1 y A3: constructivo; A2 usa Classical.em
-- (decidir si la parte izquierda/derecha de Y es vacía).
theorem prod_core (M1 M2 : Model) (w1 : M1.W) (w2 : M2.W)
    (ax1 : M1.CoreAxioms w1) (ax2 : M2.CoreAxioms w2) :
    (prodModel M1 M2).CoreAxioms (w1, w2) := by
  have ser2 : ∃ v, M2.R w2 v := by
    cases ax2.A1 with
    | intro x hx =>
      cases hx.2 with
      | intro v hv => exact ⟨v, hv.1⟩
  have contL : ∀ a, (prodModel M1 M2).Cont (w1, w2) (Sum.inl a) → M1.Cont w1 a := by
    intro a h
    cases h.2 with
    | intro v hv => exact ⟨h.1, v.1, hv.1.1, hv.2⟩
  have contR : ∀ b, (prodModel M1 M2).Cont (w1, w2) (Sum.inr b) → M2.Cont w2 b := by
    intro b h
    cases h.2 with
    | intro v hv => exact ⟨h.1, v.2, hv.1.2, hv.2⟩
  refine ⟨?_, ?_, ?_⟩
  · cases ax1.A1 with
    | intro a ha =>
      cases ha.2 with
      | intro v1 hv1 =>
        cases ser2 with
        | intro v2 hv2 => exact ⟨Sum.inl a, ha.1, (v1, v2), ⟨hv1.1, hv2⟩, hv1.2⟩
  · intro Y hNE hAll
    have hL : ∃ XL : M1.D → Prop, (∀ a, XL a → ∃ b, Y (Sum.inl b)) ∧
        ((∃ b, Y (Sum.inl b)) → M1.G w1 XL (fun a => Y (Sum.inl a))) := by
      cases Classical.em (∃ b, Y (Sum.inl b)) with
      | inl hne =>
        cases ax1.A2 (fun a => Y (Sum.inl a)) hne (fun a ha => contL a (hAll _ ha)) with
        | intro XL hXL => exact ⟨XL, fun _ _ => hne, fun _ => hXL⟩
      | inr hno => exact ⟨fun _ => False, fun _ h => False.elim h, fun h => absurd h hno⟩
    have hR : ∃ XR : M2.D → Prop, (∀ a, XR a → ∃ b, Y (Sum.inr b)) ∧
        ((∃ b, Y (Sum.inr b)) → M2.G w2 XR (fun a => Y (Sum.inr a))) := by
      cases Classical.em (∃ b, Y (Sum.inr b)) with
      | inl hne =>
        cases ax2.A2 (fun a => Y (Sum.inr a)) hne (fun a ha => contR a (hAll _ ha)) with
        | intro XR hXR => exact ⟨XR, fun _ _ => hne, fun _ => hXR⟩
      | inr hno => exact ⟨fun _ => False, fun _ h => False.elim h, fun h => absurd h hno⟩
    cases hL with
    | intro XL hXL =>
      cases hR with
      | intro XR hXR =>
        exact ⟨fun d => Sum.elim XL XR d, hNE, hXL.1, hXL.2, hXR.1, hXR.2⟩
  · intro w X Y hG
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hG.1 with
      | intro y hy =>
        cases y with
        | inl b =>
          cases (ax1.A3 w.1 _ _ (hG.2.2.1 ⟨b, hy⟩)).1 with
          | intro a ha => exact ⟨Sum.inl a, ha⟩
        | inr b =>
          cases (ax2.A3 w.2 _ _ (hG.2.2.2.2 ⟨b, hy⟩)).1 with
          | intro a ha => exact ⟨Sum.inr a, ha⟩
    · intro d hd
      cases d with
      | inl a => exact (ax1.A3 w.1 _ _ (hG.2.2.1 (hG.2.1 a hd))).2.1 a hd
      | inr a => exact (ax2.A3 w.2 _ _ (hG.2.2.2.2 (hG.2.2.2.1 a hd))).2.1 a hd
    · intro d hd
      cases d with
      | inl b => exact (ax1.A3 w.1 _ _ (hG.2.2.1 ⟨b, hd⟩)).2.2.1 b hd
      | inr b => exact (ax2.A3 w.2 _ _ (hG.2.2.2.2 ⟨b, hd⟩)).2.2.1 b hd
    · intro d hx hy
      cases d with
      | inl a => exact (ax1.A3 w.1 _ _ (hG.2.2.1 ⟨a, hy⟩)).2.2.2 a hx hy
      | inr a => exact (ax2.A3 w.2 _ _ (hG.2.2.2.2 ⟨a, hy⟩)).2.2.2 a hx hy

theorem m3_sq_core : (prodModel M3 M3).CoreAxioms (.w0, .w0) :=
  prod_core M3 M3 .w0 .w0 m3_core m3_core

-- M_poly NO es M3 × M3 (|W| = 3 vs 9; y diferencia estructural demostrada):
-- en M_poly todo fundamento contiene a u1 y u2; en M3 × M3 hay un fundamento
-- puramente izquierdo ({inl u}) que no contiene ningún elemento derecho.
theorem m_poly_not_product :
    (∀ w X Y, M_poly.G w X Y → X .u1 ∧ X .u2) ∧
    ∃ X Y, (prodModel M3 M3).G (.w0, .w0) X Y ∧ X (Sum.inl .u) ∧
      ∀ e, ¬ X (Sum.inr e) := by
  refine ⟨fun _ _ _ hG => ⟨(hG.1 .u1).mpr (Or.inl rfl), (hG.1 .u2).mpr (Or.inr rfl)⟩, ?_⟩
  refine ⟨fun d : D3 ⊕ D3 => d = Sum.inl D3.u, fun d : D3 ⊕ D3 => d = Sum.inl D3.a,
    ⟨⟨Sum.inl D3.a, rfl⟩, fun _ _ => ⟨D3.a, rfl⟩, fun _ => ?_,
      (fun _ h => by cases h), fun h => ?_⟩, rfl, (fun _ h => by cases h)⟩
  · refine ⟨fun x => ⟨fun h => Sum.inl.inj h, fun h => by subst h; exact rfl⟩, ⟨D3.a, rfl⟩, ?_⟩
    intro y hy
    have hya : y = D3.a := Sum.inl.inj hy
    cases hya
    exact ⟨trivial, fun h => by cases h⟩
  · cases h with
    | intro e he => cases he

-- ============================================================
-- 20. VERIFICADOR FINITO DECIDIBLE (soundness + completeness)
-- ============================================================
-- Modelos finitos: mundos Fin nW, dominio Fin nD, pluralidades como máscaras
-- Fin nD → Bool, G como lista finita de ternas (mundo, máscara X, máscara Y).
structure FinModel where
  nW : Nat
  nD : Nat
  R : Fin nW → Fin nW → Bool
  E : Fin nW → Fin nD → Bool
  G : List (Fin nW × (Fin nD → Bool) × (Fin nD → Bool))

-- Interpretación: G vale sobre predicados arbitrarios EXTENSIONALMENTE iguales
-- a alguna terna de la lista.
def FinModel.toModel (F : FinModel) : Model where
  W := Fin F.nW
  R := fun a b => F.R a b = true
  D := Fin F.nD
  E := fun w d => F.E w d = true
  G := fun w X Y => ∃ t, t ∈ F.G ∧ t.1 = w ∧ (∀ d, X d ↔ t.2.1 d = true) ∧
    (∀ d, Y d ↔ t.2.2 d = true)

def consB {n : Nat} (b : Bool) (f : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val = 0 then b else f ⟨i.val - 1, by omega⟩

def allMasks : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun _ => false]
  | n + 1 => (allMasks n).flatMap (fun f => [consB false f, consB true f])

theorem allMasks_complete : ∀ (n : Nat) (g : Fin n → Bool),
    ∃ f, f ∈ allMasks n ∧ ∀ i, f i = g i
  | 0, _ => ⟨fun _ => false, List.mem_singleton.mpr rfl, fun i => i.elim0⟩
  | n + 1, g => by
    cases allMasks_complete n (fun i => g ⟨i.val + 1, by omega⟩) with
    | intro f hf =>
      refine ⟨consB (g ⟨0, by omega⟩) f, ?_, ?_⟩
      · apply List.mem_flatMap.mpr
        refine ⟨f, hf.1, ?_⟩
        cases g ⟨0, by omega⟩ <;> simp
      · intro i
        unfold consB
        split
        · rename_i h
          exact congrArg g (Fin.ext h.symm)
        · rename_i h
          rw [hf.2]
          exact congrArg g (Fin.ext (show i.val - 1 + 1 = i.val by omega))

abbrev FinModel.ContB (F : FinModel) (w0 : Fin F.nW) (d : Fin F.nD) : Prop :=
  F.E w0 d = true ∧ ∃ v, F.R w0 v = true ∧ ¬ F.E v d = true

abbrev FinModel.ChkA1 (F : FinModel) (w0 : Fin F.nW) : Prop := ∃ d, F.ContB w0 d

abbrev FinModel.ChkA2 (F : FinModel) (w0 : Fin F.nW) : Prop :=
  ∀ ys, ys ∈ allMasks F.nD → (∃ d, ys d = true) → (∀ d, ys d = true → F.ContB w0 d) →
    ∃ t, t ∈ F.G ∧ t.1 = w0 ∧ ∀ d, t.2.2 d = ys d

abbrev FinModel.ChkA3 (F : FinModel) : Prop :=
  ∀ t, t ∈ F.G → (∃ d, t.2.1 d = true) ∧ (∀ d, t.2.1 d = true → F.E t.1 d = true) ∧
    (∀ d, t.2.2 d = true → F.E t.1 d = true) ∧ (∀ d, t.2.1 d = true → ¬ t.2.2 d = true)

abbrev FinModel.Chk (F : FinModel) (w0 : Fin F.nW) : Prop :=
  F.ChkA1 w0 ∧ F.ChkA2 w0 ∧ F.ChkA3

def FinModel.check (F : FinModel) (w0 : Fin F.nW) : Bool := decide (F.Chk w0)

theorem FinModel.chk_iff_core (F : FinModel) (w0 : Fin F.nW) :
    F.Chk w0 ↔ F.toModel.CoreAxioms w0 := by
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · intro Y hNE hAll
      let g : Fin F.nD → Bool := fun d => @decide (Y d) (Classical.propDecidable _)
      cases allMasks_complete F.nD g with
      | intro f hf =>
        have hfY : ∀ d, f d = true ↔ Y d := fun d => by
          rw [hf.2 d]
          exact @decide_eq_true_iff (Y d) (Classical.propDecidable _)
        cases h.2.1 f hf.1
            (by cases hNE with | intro y hy => exact ⟨y, (hfY y).mpr hy⟩)
            (fun d hd => hAll d ((hfY d).mp hd)) with
        | intro t ht =>
          exact ⟨fun d => t.2.1 d = true, t, ht.1, ht.2.1, fun _ => Iff.rfl,
            fun d => by rw [ht.2.2 d]; exact (hfY d).symm⟩
    · intro w X Y hG
      cases hG with
      | intro t ht =>
        have c := h.2.2 t ht.1
        have hw : t.1 = w := ht.2.1
        cases hw
        refine ⟨?_, fun d hd => c.2.1 d ((ht.2.2.1 d).mp hd),
          fun d hd => c.2.2.1 d ((ht.2.2.2 d).mp hd),
          fun d hx hy => c.2.2.2 d ((ht.2.2.1 d).mp hx) ((ht.2.2.2 d).mp hy)⟩
        cases c.1 with
        | intro d hd => exact ⟨d, (ht.2.2.1 d).mpr hd⟩
  · intro ax
    refine ⟨ax.A1, ?_, ?_⟩
    · intro ys _ hne hsub
      cases ax.A2 (fun d => ys d = true) hne hsub with
      | intro X hX =>
        cases hX with
        | intro t ht =>
          exact ⟨t, ht.1, ht.2.1, fun d => Bool.eq_iff_iff.mpr (ht.2.2.2 d).symm⟩
    · intro t ht
      have c := ax.A3 t.1 (fun d => t.2.1 d = true) (fun d => t.2.2 d = true)
        ⟨t, ht, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

-- Corrección + completitud del verificador para el núcleo.
theorem FinModel.check_correct (F : FinModel) (w0 : Fin F.nW) :
    F.check w0 = true ↔ F.toModel.CoreAxioms w0 :=
  decide_eq_true_iff.trans (F.chk_iff_core w0)

-- Separación: corrección (clásica) y completitud (constructiva) del verificador.
theorem FinModel.chk_sound (F : FinModel) (w0 : Fin F.nW) :
    F.Chk w0 → F.toModel.CoreAxioms w0 := by
  intro h
  refine ⟨h.1, ?_, ?_⟩
  · intro Y hNE hAll
    let g : Fin F.nD → Bool := fun d => @decide (Y d) (Classical.propDecidable _)
    cases allMasks_complete F.nD g with
    | intro f hf =>
      have hfY : ∀ d, f d = true ↔ Y d := fun d => by
        rw [hf.2 d]
        exact @decide_eq_true_iff (Y d) (Classical.propDecidable _)
      cases h.2.1 f hf.1
          (by cases hNE with | intro y hy => exact ⟨y, (hfY y).mpr hy⟩)
          (fun d hd => hAll d ((hfY d).mp hd)) with
      | intro t ht =>
        exact ⟨fun d => t.2.1 d = true, t, ht.1, ht.2.1, fun _ => Iff.rfl,
          fun d => by rw [ht.2.2 d]; exact (hfY d).symm⟩
  · intro w X Y hG
    cases hG with
    | intro t ht =>
      have c := h.2.2 t ht.1
      have hw : t.1 = w := ht.2.1
      cases hw
      refine ⟨?_, fun d hd => c.2.1 d ((ht.2.2.1 d).mp hd),
        fun d hd => c.2.2.1 d ((ht.2.2.2 d).mp hd),
        fun d hx hy => c.2.2.2 d ((ht.2.2.1 d).mp hx) ((ht.2.2.2 d).mp hy)⟩
      cases c.1 with
      | intro d hd => exact ⟨d, (ht.2.2.1 d).mpr hd⟩

theorem FinModel.chk_complete (F : FinModel) (w0 : Fin F.nW) :
    F.toModel.CoreAxioms w0 → F.Chk w0 := by
  intro ax
  refine ⟨ax.A1, ?_, ?_⟩
  · intro ys _ hne hsub
    cases ax.A2 (fun d => ys d = true) hne hsub with
    | intro X hX =>
      cases hX with
      | intro t ht =>
        exact ⟨t, ht.1, ht.2.1, fun d => Bool.eq_iff_iff.mpr (ht.2.2.2 d).symm⟩
  · intro t ht
    have c := ax.A3 t.1 (fun d => t.2.1 d = true) (fun d => t.2.2 d = true)
      ⟨t, ht, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

theorem FinModel.check_sound (F : FinModel) (w0 : Fin F.nW) :
    F.check w0 = true → F.toModel.CoreAxioms w0 :=
  fun h => F.chk_sound w0 (of_decide_eq_true h)

theorem FinModel.check_complete (F : FinModel) (w0 : Fin F.nW) :
    F.toModel.CoreAxioms w0 → F.check w0 = true :=
  fun h => decide_eq_true (F.chk_complete w0 h)

-- Capas: Transitive, UniversalFrom, existencia de necesario, Asymmetric.
abbrev FinModel.ChkTrans (F : FinModel) : Prop :=
  ∀ a b c, F.R a b = true → F.R b c = true → F.R a c = true
abbrev FinModel.ChkUniv (F : FinModel) (w0 : Fin F.nW) : Prop := ∀ v, F.R w0 v = true
abbrev FinModel.ChkNec (F : FinModel) (w0 : Fin F.nW) : Prop :=
  ∃ d, F.E w0 d = true ∧ ∀ v, F.R w0 v = true → F.E v d = true
abbrev FinModel.ChkAsym (F : FinModel) (w : Fin F.nW) : Prop :=
  ∀ t, t ∈ F.G → ∀ t', t' ∈ F.G →
    ¬ (t.1 = w ∧ t'.1 = w ∧ (∀ d, t'.2.1 d = t.2.2 d) ∧ (∀ d, t'.2.2 d = t.2.1 d))

def FinModel.checkTrans (F : FinModel) : Bool := decide F.ChkTrans
def FinModel.checkUniv (F : FinModel) (w0 : Fin F.nW) : Bool := decide (F.ChkUniv w0)
def FinModel.checkNec (F : FinModel) (w0 : Fin F.nW) : Bool := decide (F.ChkNec w0)
def FinModel.checkAsym (F : FinModel) (w : Fin F.nW) : Bool := decide (F.ChkAsym w)

theorem FinModel.checkTrans_correct (F : FinModel) :
    F.checkTrans = true ↔ F.toModel.Transitive := decide_eq_true_iff
theorem FinModel.checkUniv_correct (F : FinModel) (w0 : Fin F.nW) :
    F.checkUniv w0 = true ↔ F.toModel.UniversalFrom w0 := decide_eq_true_iff
theorem FinModel.checkNec_correct (F : FinModel) (w0 : Fin F.nW) :
    F.checkNec w0 = true ↔ ∃ z, F.toModel.NecEx w0 z := decide_eq_true_iff

theorem FinModel.chkAsym_iff (F : FinModel) (w : Fin F.nW) :
    F.ChkAsym w ↔ F.toModel.Asymmetric w := by
  constructor
  · intro h X Y hXY hYX
    cases hXY with
    | intro t ht =>
      cases hYX with
      | intro t' ht' =>
        apply h t ht.1 t' ht'.1
        refine ⟨ht.2.1, ht'.2.1, fun d => Bool.eq_iff_iff.mpr ?_, fun d => Bool.eq_iff_iff.mpr ?_⟩
        · exact (ht'.2.2.1 d).symm.trans (ht.2.2.2 d)
        · exact (ht'.2.2.2 d).symm.trans (ht.2.2.1 d)
  · intro hA t ht t' ht' heq
    apply hA (fun d => t.2.1 d = true) (fun d => t.2.2 d = true)
      ⟨t, ht, heq.1, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    refine ⟨t', ht', heq.2.1, fun d => ?_, fun d => ?_⟩
    · rw [heq.2.2.1 d]
    · rw [heq.2.2.2 d]

theorem FinModel.checkAsym_correct (F : FinModel) (w : Fin F.nW) :
    F.checkAsym w = true ↔ F.toModel.Asymmetric w :=
  decide_eq_true_iff.trans (F.chkAsym_iff w)

-- Instancias. Dominio: 0 = u, 1 = a, 2 = b. Mundo 1 sin b, mundo 2 sin a.
def mU : Fin 3 → Bool := fun d => d.val == 0
def mA : Fin 3 → Bool := fun d => d.val == 1
def mB : Fin 3 → Bool := fun d => d.val == 2
def mAB : Fin 3 → Bool := fun d => d.val == 1 || d.val == 2

def E3f : Fin 3 → Fin 3 → Bool :=
  fun w d => !(w.val == 1 && d.val == 2) && !(w.val == 2 && d.val == 1)

def f0 : Fin 3 := 0

-- Análogo finito de M3 (fundamentos sólo en w0; basta para el núcleo).
def F3 : FinModel :=
  { nW := 3, nD := 3, R := fun _ _ => true, E := E3f,
    G := [(f0, mU, mA), (f0, mU, mB), (f0, mU, mAB)] }

-- Mutantes que DEBEN ser rechazados.
def F3_noA1 : FinModel := { F3 with E := fun _ _ => true }
def F3_noA2 : FinModel := { F3 with G := [] }
def F3_noA3 : FinModel :=
  { F3 with G := [(f0, mU, mA), (f0, mU, mB), (f0, mU, mAB), (f0, mA, mA)] }

theorem F3_accepted : F3.check f0 = true := by decide
theorem F3_noA1_rejected : F3_noA1.check f0 = false := by decide
theorem F3_noA2_rejected : F3_noA2.check f0 = false := by decide
theorem F3_noA3_rejected : F3_noA3.check f0 = false := by decide
theorem F3_layers :
    F3.checkTrans = true ∧ F3.checkUniv f0 = true ∧
    F3.checkNec f0 = true ∧ F3.checkAsym f0 = true := by decide

-- Consecuencias en el modelo interpretado (vía corrección de los verificadores).
theorem F3_all_checked :
    F3.toModel.CoreAxioms f0 ∧ F3.toModel.Transitive ∧ F3.toModel.UniversalFrom f0 ∧
    (∃ z, F3.toModel.NecEx f0 z) ∧ F3.toModel.Asymmetric f0 :=
  ⟨(F3.check_correct f0).mp F3_accepted, (F3.checkTrans_correct).mp F3_layers.1,
   (F3.checkUniv_correct f0).mp F3_layers.2.1, (F3.checkNec_correct f0).mp F3_layers.2.2.1,
   (F3.checkAsym_correct f0).mp F3_layers.2.2.2⟩

theorem F3_core : F3.toModel.CoreAxioms f0 := (F3.check_correct f0).mp F3_accepted
theorem F3_noA1_not_core : ¬ F3_noA1.toModel.CoreAxioms f0 := fun h => by
  have := F3_noA1.check_complete f0 h
  rw [F3_noA1_rejected] at this
  cases this
theorem F3_noA2_not_core : ¬ F3_noA2.toModel.CoreAxioms f0 := fun h => by
  have := F3_noA2.check_complete f0 h
  rw [F3_noA2_rejected] at this
  cases this
theorem F3_noA3_not_core : ¬ F3_noA3.toModel.CoreAxioms f0 := fun h => by
  have := F3_noA3.check_complete f0 h
  rw [F3_noA3_rejected] at this
  cases this


-- ############################################################
-- v3.1
-- ############################################################

-- ============================================================
-- 21. CAMINO WF SOBRE LA PROPIA G DEL MODELO (fundamentación singular real)
-- ============================================================
-- G: en w0, {0} fundamenta cada singleton {n} con n ≠ 0. Nada más.
def M_wf2 : Model where
  W := W2
  R := fun _ _ => True
  D := Nat
  E := E_wf
  G := fun w X Y => w = .w0 ∧ (∀ x, X x ↔ x = 0) ∧ ∃ n : Nat, n ≠ 0 ∧ ∀ y, Y y ↔ y = n

theorem m_wf2_inducedSG (x y : Nat) (h : inducedSG M_wf2 .w0 x y) : x = 0 ∧ y ≠ 0 := by
  cases h with
  | intro X h1 =>
    cases h1 with
    | intro Y h2 =>
      cases h2.1.2.2 with
      | intro n hn =>
        refine ⟨(h2.1.2.1 x).mp h2.2.1, ?_⟩
        have hy : y = n := (hn.2 y).mp h2.2.2
        intro h0
        exact hn.1 (hy.symm.trans h0)

-- Buena fundación de inducedSG (la relación inducida por la G del modelo),
-- PSR singular respecto de esa misma relación, A1, A3, ¬A2 (testigo {1,2}) y
-- existencia de un necesario.
theorem wf_path_without_A2_own :
    WellFounded (inducedSG M_wf2 .w0) ∧
    PSR_sing M_wf2 .w0 (inducedSG M_wf2 .w0) ∧
    M_wf2.AxA1 .w0 ∧ M_wf2.AxA3 ∧ ¬ M_wf2.AxA2 .w0 ∧ ∃ z, M_wf2.NecEx .w0 z := by
  have acc0 : Acc (inducedSG M_wf2 .w0) (0 : Nat) :=
    Acc.intro _ (fun x hx => absurd rfl (m_wf2_inducedSG x 0 hx).2)
  refine ⟨WellFounded.intro (fun y => Acc.intro y (fun x hx => by
      have h0 : x = (0 : Nat) := (m_wf2_inducedSG x y hx).1
      cases h0
      exact acc0)), ?_, ⟨(1 : Nat), trivial, .w1, trivial, (fun h => by cases h)⟩, ?_, ?_,
    ⟨(0 : Nat), trivial, fun v _ => by cases v <;> first | exact trivial | rfl⟩⟩
  · intro y hy
    have hy0 : y ≠ (0 : Nat) := by
      intro h
      cases h
      cases hy.2 with
      | intro v hv =>
        cases v
        · exact hv.2 trivial
        · exact hv.2 rfl
    exact ⟨(0 : Nat), ⟨fun x : Nat => x = 0, fun z : Nat => z = y,
      ⟨rfl, fun _ => Iff.rfl, y, hy0, fun _ => Iff.rfl⟩, rfl, rfl⟩, trivial⟩
  · intro w X Y hG
    cases hG.1
    cases hG.2.2 with
    | intro n hn =>
      refine ⟨⟨(0 : Nat), (hG.2.1 (0 : Nat)).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
      intro x hx hy
      have h1 : x = (0 : Nat) := (hG.2.1 x).mp hx
      have h2 : x = n := (hn.2 x).mp hy
      exact hn.1 (h2.symm.trans h1)
  · intro hA2
    cases hA2 (fun y : Nat => y = 1 ∨ y = 2) ⟨(1 : Nat), Or.inl rfl⟩
        (fun y hy => by
          cases hy with
          | inl h => cases h; exact ⟨trivial, .w1, trivial, (fun h => by cases h)⟩
          | inr h => cases h; exact ⟨trivial, .w1, trivial, (fun h => by cases h)⟩) with
    | intro X hG =>
      cases hG.2.2 with
      | intro n hn =>
        have h1 : (1 : Nat) = n := (hn.2 1).mp (Or.inl rfl)
        have h2 : (2 : Nat) = n := (hn.2 2).mp (Or.inr rfl)
        have h12 : (1 : Nat) = 2 := h1.trans h2.symm
        cases h12

-- ============================================================
-- 22. ESPEJO POSITIVO DE PRUSS: PSR débil "de mundo" (estilo Gale–Pruss/BCCF)
-- ============================================================
-- En algún mundo accesible v, la TOTALIDAD de lo contingente en v está fundamentada.
def WeakA2_World (M : Model) (w0 : M.W) : Prop :=
  ∃ v, M.R w0 v ∧ ∃ X, M.G v X (M.Cont v)

-- Variante más fuerte y verdadera (premisa local exacta): si el v testigo ve de
-- vuelta a w0 y ve todo lo que w0 ve, A3 basta. Sin A1, sin A2. Constructivo
-- (conclusión en forma ¬¬).
theorem weakA2World_local_constructive (M : Model) (w0 : M.W) (hA3 : M.AxA3)
    (hW : WeakA2_World M w0)
    (hLoc : ∀ v, M.R w0 v → M.R v w0 ∧ ∀ u, M.R w0 u → M.R v u) :
    ∃ z, ¬¬ M.E w0 z ∧ ∀ u, M.R w0 u → ¬¬ M.E u z := by
  cases hW with
  | intro v hv =>
    cases hv.2 with
    | intro X hX =>
      have c := hA3 v X (M.Cont v) hX
      cases c.1 with
      | intro x hx =>
        have hEv := c.2.1 x hx
        have key : ∀ u, M.R v u → ¬¬ M.E u x :=
          fun u hRu hn => c.2.2.2 x hx ⟨hEv, u, hRu, hn⟩
        exact ⟨x, key w0 (hLoc v hv.1).1, fun u hu => key u ((hLoc v hv.1).2 u hu)⟩

-- S5 (simetría + transitividad) da la premisa local. Constructivo.
theorem weakA2World_S5_constructive (M : Model) (w0 : M.W) (hA3 : M.AxA3)
    (hSym : ∀ a b, M.R a b → M.R b a) (hTrans : M.Transitive) (hW : WeakA2_World M w0) :
    ∃ z, ¬¬ M.E w0 z ∧ ∀ u, M.R w0 u → ¬¬ M.E u z :=
  weakA2World_local_constructive M w0 hA3 hW
    (fun v hv => ⟨hSym w0 v hv, fun u hu => hTrans v w0 u (hSym w0 v hv) hu⟩)

-- Versión clásica: ∃ z, NecEx w0 z.
theorem weakA2World_S5 (M : Model) (w0 : M.W) (hA3 : M.AxA3)
    (hSym : ∀ a b, M.R a b → M.R b a) (hTrans : M.Transitive) (hW : WeakA2_World M w0) :
    ∃ z, M.NecEx w0 z := by
  cases weakA2World_S5_constructive M w0 hA3 hSym hTrans hW with
  | intro z hz =>
    exact ⟨z, Classical.byContradiction hz.1,
      fun u hu => Classical.byContradiction (hz.2 u hu)⟩

-- Contramodelo S4 (reflexiva + transitiva, NO simétrica): WeakA2_World, A3 global
-- y A1 valen, y no hay necesario en w0. Falla exactamente R v w0.
def R_s4w : W2 → W2 → Prop
  | .w1, .w0 => False
  | _, _ => True

def E_s4w : W2 → Dg → Prop
  | .w0, .a => True
  | .w1, .g => True
  | _, _ => False

def M_s4w : Model where
  W := W2
  R := R_s4w
  D := Dg
  E := E_s4w
  G := fun w X Y => w = .w1 ∧ (∀ x, X x ↔ x = .g) ∧ ∀ y, ¬ Y y

theorem weakA2World_S4_countermodel :
    (∀ w, M_s4w.R w w) ∧ M_s4w.Transitive ∧ ¬ (∀ a b, M_s4w.R a b → M_s4w.R b a) ∧
    WeakA2_World M_s4w .w0 ∧ M_s4w.AxA3 ∧ M_s4w.AxA1 .w0 ∧
    ¬ ∃ z, M_s4w.NecEx .w0 z := by
  refine ⟨fun w => by cases w <;> exact trivial, ?_, fun h => h .w0 .w1 trivial, ?_, ?_,
    ⟨.a, trivial, .w1, trivial, fun h => h⟩, ?_⟩
  · intro x y z h1 h2
    cases x <;> cases y <;> cases z <;>
      first | exact trivial | exact False.elim h1 | exact False.elim h2
  · refine ⟨.w1, trivial, fun x => x = .g, rfl, fun _ => Iff.rfl, ?_⟩
    intro y hy
    cases hy.2 with
    | intro u hu =>
      cases u
      · exact hu.1
      · exact hu.2 hy.1
  · intro w X Y hG
    cases hG.1
    refine ⟨⟨.g, (hG.2.1 .g).mpr rfl⟩, ?_, fun y hy => absurd hy (hG.2.2 y),
      fun x _ hy => hG.2.2 x hy⟩
    intro x hx
    have h := (hG.2.1 x).mp hx
    cases h
    exact trivial
  · intro h
    cases h with
    | intro z hz =>
      cases z
      · exact hz.1
      · exact hz.2 .w1 trivial


-- ############################################################
-- v3.2
-- ############################################################

-- ============================================================
-- 23. CAPA ST (espaciotemporal)
-- ============================================================
-- Hipótesis de capa: en w0, todo lo espaciotemporal es contingente.
def STImpliesCont (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop :=
  ∀ x, ST w0 x → M.Cont w0 x

-- El fundamento de la contingencia es no espaciotemporal. Constructivo.
theorem ground_not_ST (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (ST : M.W → M.D → Prop) (hST : STImpliesCont M w0 ST) :
    ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ x, X x) ∧ ∀ x, X x → ¬ ST w0 x := by
  cases Model.theorem1a_constructive_ground M w0 ax with
  | intro X hX =>
    exact ⟨X, hX.1, hX.2.1, fun x hx hs => hX.2.2.2 x hx (hST x hs)⟩

-- Independencia: en M3 con ST := {u}, el núcleo vale, ST → Cont falla, y el
-- único fundamento es un necesario espaciotemporal.
def ST_m3 : W3 → D3 → Prop := fun _ x => x = .u

theorem indep_ST :
    M3.CoreAxioms .w0 ∧ ¬ STImpliesCont M3 .w0 ST_m3 ∧
    (∃ z, M3.NecEx .w0 z ∧ ST_m3 .w0 z) ∧
    ∀ X, M3.G .w0 X (M3.Cont .w0) → ∀ x, X x → ST_m3 .w0 x := by
  refine ⟨m3_core, ?_, ⟨.u, ⟨trivial, fun v _ => by cases v <;> exact trivial⟩, rfl⟩, ?_⟩
  · intro h
    cases (h .u rfl).2 with
    | intro v hv => cases v <;> exact hv.2 trivial
  · intro X hG x hx
    exact (hG.1 x).mp hx

-- ============================================================
-- 24. AUTORREFUTACIÓN: qué principio explicativo obliga a A2
-- ============================================================
-- (a) A2 se DESCOMPONE exactamente en dos principios de práctica explicativa:
--   J_sing: todo contingente individual tiene explicación (fundamento);
--   J_agg : si cada miembro de una pluralidad contingente está explicado,
--           la pluralidad está explicada (agregación, posiblemente infinita).
def J_sing (M : Model) (w0 : M.W) : Prop :=
  ∀ y, M.Cont w0 y → ∃ X, M.G w0 X (fun z => z = y)

def J_agg (M : Model) (w0 : M.W) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) →
    (∀ y, Y y → ∃ X, M.G w0 X (fun z => z = y)) → ∃ X, M.G w0 X Y

-- A2 ⇔ J_sing ∧ J_agg. Constructivo.
theorem A2_iff_sing_agg (M : Model) (w0 : M.W) :
    M.AxA2 w0 ↔ J_sing M w0 ∧ J_agg M w0 := by
  constructor
  · intro hA2
    refine ⟨fun y hy => hA2 (fun z => z = y) ⟨y, rfl⟩ (fun z hz => by cases hz; exact hy),
      fun Y hNE hAll _ => hA2 Y hNE hAll⟩
  · intro h Y hNE hAll
    exact h.2 Y hNE hAll (fun y hy => h.1 y (hAll y hy))

-- Forma "autorrefutación": quien niega A2 debe negar J_sing o J_agg.
theorem not_A2_forces (M : Model) (w0 : M.W) (h : ¬ M.AxA2 w0) :
    ¬ (J_sing M w0 ∧ J_agg M w0) :=
  fun hJ => h ((A2_iff_sing_agg M w0).mpr hJ)

-- (b) La salida exacta del ateo: aceptar J_sing y negar la agregación.
-- M_Hume: J_sing vale y J_agg falla.
theorem hume_keeps_sing_drops_agg : J_sing M_Hume .w0 ∧ ¬ J_agg M_Hume .w0 := by
  have hs : J_sing M_Hume .w0 := m_hume_separation.2.2.1
  exact ⟨hs, fun hAgg => m_hume_separation.2.2.2.1 ((A2_iff_sing_agg M_Hume .w0).mpr ⟨hs, hAgg⟩)⟩

-- M_FinHume: J_sing y agregación FINITA (PSR_fin) valen; agregación infinita falla.
theorem finhume_keeps_finite_agg :
    J_sing M_FinHume .w0 ∧ PSR_fin M_FinHume .w0 ∧ ¬ J_agg M_FinHume .w0 := by
  have hs : J_sing M_FinHume .w0 := by
    intro y _
    exact ⟨fun x => x = listSum [y] + 1, rfl, [y], ⟨y, List.mem_singleton.mpr rfl⟩,
      fun z => List.mem_singleton.symm, fun _ => Iff.rfl⟩
  exact ⟨hs, fin_psr_not_enough.1,
    fun hAgg => fin_psr_not_enough.2.2.2.2 ((A2_iff_sing_agg M_FinHume .w0).mpr ⟨hs, hAgg⟩)⟩

-- (c) Argumento modal de Pruss sobre PROPOSICIONES (conjuntos de mundos).
-- Expl w p: "p está explicada en w". Contingencia verdadera en w0:
def PCont {W : Type} (R : W → W → Prop) (w0 : W) (p : W → Prop) : Prop :=
  p w0 ∧ ∃ v, R w0 v ∧ ¬ p v

-- Premisas: factividad, distribución sobre conjunciones (explicar p∧q explica p),
-- PSR débil (toda verdad contingente en w0 es POSIBLEMENTE explicada), aplicada
-- también a proposiciones que mencionan Expl. Conclusión: PSR fuerte en w0
-- (forma ¬¬). Sin axiomas y SIN ninguna condición sobre R (ni S5).
theorem pruss_weak_to_strong {W : Type} (R : W → W → Prop)
    (Expl : W → (W → Prop) → Prop) (w0 : W)
    (hFact : ∀ w p, Expl w p → p w)
    (hDist : ∀ w (p q : W → Prop), Expl w (fun u => p u ∧ q u) → Expl w p)
    (hWeak : ∀ p, PCont R w0 p → ∃ v, R w0 v ∧ Expl v p) :
    ∀ q, PCont R w0 q → ¬¬ Expl w0 q := by
  intro q hq hNo
  have hr : PCont R w0 (fun u => q u ∧ ¬ Expl u q) := by
    refine ⟨⟨hq.1, hNo⟩, ?_⟩
    cases hq.2 with
    | intro v hv => exact ⟨v, hv.1, fun h => hv.2 h.1⟩
  cases hWeak _ hr with
  | intro v hv =>
    exact (hFact v _ hv.2).2 (hDist v q (fun u => ¬ Expl u q) hv.2)

theorem pruss_weak_to_strong_classical {W : Type} (R : W → W → Prop)
    (Expl : W → (W → Prop) → Prop) (w0 : W)
    (hFact : ∀ w p, Expl w p → p w)
    (hDist : ∀ w (p q : W → Prop), Expl w (fun u => p u ∧ q u) → Expl w p)
    (hWeak : ∀ p, PCont R w0 p → ∃ v, R w0 v ∧ Expl v p) :
    ∀ q, PCont R w0 q → Expl w0 q :=
  fun q hq => Classical.byContradiction (pruss_weak_to_strong R Expl w0 hFact hDist hWeak q hq)

-- Forma autorrefutación: quien acepta factividad y distribución y niega el PSR
-- fuerte (hay una verdad contingente inexplicada) debe negar el PSR débil.
theorem pruss_self_refutation {W : Type} (R : W → W → Prop)
    (Expl : W → (W → Prop) → Prop) (w0 : W)
    (hFact : ∀ w p, Expl w p → p w)
    (hDist : ∀ w (p q : W → Prop), Expl w (fun u => p u ∧ q u) → Expl w p)
    (hBrute : ∃ q, PCont R w0 q ∧ ¬ Expl w0 q) :
    ¬ ∀ p, PCont R w0 p → ∃ v, R w0 v ∧ Expl v p := by
  intro hWeak
  cases hBrute with
  | intro q hq => exact pruss_weak_to_strong R Expl w0 hFact hDist hWeak q hq.1 hq.2

-- Las premisas son consistentes, pero el modelo trivial (Expl = verdad) muestra
-- que sin una restricción tipo A3 (nada se explica a sí mismo) el PSR fuerte
-- resultante es vacío de contenido.
theorem pruss_premises_consistent :
    (∀ (w : Bool) (p : Bool → Prop), (fun w p => p w : Bool → (Bool → Prop) → Prop) w p → p w) ∧
    (∀ (w : Bool) (p q : Bool → Prop),
      (fun w p => p w : Bool → (Bool → Prop) → Prop) w (fun u => p u ∧ q u) →
      (fun w p => p w : Bool → (Bool → Prop) → Prop) w p) ∧
    (∀ p, PCont (fun _ _ => True : Bool → Bool → Prop) false p →
      ∃ v, True ∧ (fun w p => p w : Bool → (Bool → Prop) → Prop) v p) :=
  ⟨fun _ _ h => h, fun _ _ _ h => h.1, fun _ hp => ⟨false, trivial, hp.1⟩⟩

-- La distribución es indispensable: con factividad y PSR débil, pero sin
-- distribución, puede haber una verdad contingente inexplicada (W3, R universal).
def R3u : W3 → W3 → Prop := fun _ _ => True

def Expl3 : W3 → (W3 → Prop) → Prop :=
  fun w p => p w ∧ (w ≠ W3.w0 ∨ ∀ v, p v → v = W3.w0)

theorem pruss_needs_distribution :
    (∀ w p, Expl3 w p → p w) ∧
    (∀ p, PCont R3u .w0 p → ∃ v, R3u .w0 v ∧ Expl3 v p) ∧
    (∃ q, PCont R3u .w0 q ∧ ¬ Expl3 .w0 q) ∧
    ¬ (∀ w (p q : W3 → Prop), Expl3 w (fun u => p u ∧ q u) → Expl3 w p) := by
  have hNot : ¬ Expl3 .w0 (fun w => w = .w0 ∨ w = .w1) := by
    intro h
    cases h.2 with
    | inl h' => exact h' rfl
    | inr h' =>
      have h1 := h' .w1 (Or.inr rfl)
      cases h1
  refine ⟨fun _ _ h => h.1, ?_, ⟨fun w => w = .w0 ∨ w = .w1, ⟨Or.inl rfl, .w2, trivial,
    fun h => by cases h with | inl h => cases h | inr h => cases h⟩, hNot⟩, ?_⟩
  · intro p hp
    cases Classical.em (p .w1) with
    | inl h1 => exact ⟨.w1, trivial, h1, Or.inl (fun h => by cases h)⟩
    | inr n1 =>
      cases Classical.em (p .w2) with
      | inl h2 => exact ⟨.w2, trivial, h2, Or.inl (fun h => by cases h)⟩
      | inr n2 =>
        refine ⟨.w0, trivial, hp.1, Or.inr ?_⟩
        intro v hv
        cases v
        · rfl
        · exact absurd hv n1
        · exact absurd hv n2
  · intro hD
    exact hNot (hD .w0 (fun w => w = .w0 ∨ w = .w1) (fun w => w = .w0)
      ⟨⟨Or.inl rfl, rfl⟩, Or.inr (fun _ hv => hv.2)⟩)


-- ############################################################
-- v3.3 — PUENTE: explicación proposicional (Pruss) ↔ G sobre entidades
-- ############################################################
-- Principios de puente tomados de la literatura (ver informe):
--  * Necesitación del hacedor de verdad (truthmaker necessitarianism): si Y
--    existe, p es verdadera (Cameron; IEP "Truthmaker Theory").
--  * Hacer verdadero = que la verdad de p esté fundada en la existencia de Y
--    (Correia; Correia–Schnieder 2012).
--  * Existential Grounding (Fine, "Some Puzzles of Ground").
-- Aquí: una proposición está explicada en w si la hace verdadera (por
-- necesitación) una pluralidad que existe en w y TIENE fundamento G en w.

-- ============================================================
-- 25. DEFINICIONES DEL PUENTE
-- ============================================================
-- Proposición existencial de una pluralidad: "todos los Y existen".
def ExProp (M : Model) (Y : M.D → Prop) : M.W → Prop := fun w => M.JointEx w Y

-- Y hace verdadera p (necesitación): en todo mundo donde Y existe, p vale.
def Makes (M : Model) (Y : M.D → Prop) (p : M.W → Prop) : Prop :=
  ∀ v, M.JointEx v Y → p v

-- Explicación inducida por G.
def ExplG (M : Model) (w : M.W) (p : M.W → Prop) : Prop :=
  ∃ X Y, M.G w X Y ∧ M.JointEx w Y ∧ Makes M Y p

-- (a) Factividad. Constructivo.
theorem explG_factive (M : Model) (w : M.W) (p : M.W → Prop) (h : ExplG M w p) : p w := by
  cases h with
  | intro X h1 =>
    cases h1 with
    | intro Y h2 => exact h2.2.2 w h2.2.1

-- (b) Monotonía (luego distribución sobre conjunciones). Constructivo.
theorem explG_mono (M : Model) (w : M.W) (p q : M.W → Prop) (hpq : ∀ v, p v → q v)
    (h : ExplG M w p) : ExplG M w q := by
  cases h with
  | intro X h1 =>
    cases h1 with
    | intro Y h2 => exact ⟨X, Y, h2.1, h2.2.1, fun v hv => hpq v (h2.2.2 v hv)⟩

theorem explG_dist (M : Model) (w : M.W) (p q : M.W → Prop)
    (h : ExplG M w (fun u => p u ∧ q u)) : ExplG M w p :=
  explG_mono M w _ p (fun _ h => h.1) h

-- La ExProp de una pluralidad no vacía de contingentes es una verdad contingente.
theorem exprop_contingent (M : Model) (w0 : M.W) (Y : M.D → Prop)
    (hNE : ∃ y, Y y) (hAll : ∀ y, Y y → M.Cont w0 y) : PCont M.R w0 (ExProp M Y) :=
  Model.lemma1_joint_contingency M w0 Y hNE hAll

-- PSR proposicional fuerte restringido a ExProps de pluralidades contingentes.
def StrongPSR_Ex (M : Model) (w0 : M.W) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → ExplG M w0 (ExProp M Y)

-- Herencia del fundamento: si una pluralidad fundamentada y existente Y
-- necesita la existencia de una pluralidad contingente Y0, Y0 tiene fundamento.
def GroundInheritance (M : Model) (w0 : M.W) : Prop :=
  ∀ (X Y Y0 : M.D → Prop), M.G w0 X Y → M.JointEx w0 Y → Makes M Y (ExProp M Y0) →
    (∃ y, Y0 y) → (∀ y, Y0 y → M.Cont w0 y) → ∃ X', M.G w0 X' Y0

-- ============================================================
-- 26. TRADUCCIÓN A2 ↔ PSR PROPOSICIONAL (sobre ExProps)
-- ============================================================
-- (c) A2 ⇒ PSR fuerte sobre ExProps. Constructivo; no necesita herencia.
theorem A2_to_strongPSR_Ex (M : Model) (w0 : M.W) (hA2 : M.AxA2 w0) :
    StrongPSR_Ex M w0 := by
  intro Y hNE hAll
  cases hA2 Y hNE hAll with
  | intro X hX => exact ⟨X, Y, hX, fun y hy => (hAll y hy).1, fun _ h => h⟩

-- (d) PSR fuerte sobre ExProps + herencia ⇒ A2. Constructivo.
theorem strongPSR_Ex_to_A2 (M : Model) (w0 : M.W) (hInh : GroundInheritance M w0)
    (hS : StrongPSR_Ex M w0) : M.AxA2 w0 := by
  intro Y hNE hAll
  cases hS Y hNE hAll with
  | intro X h1 =>
    cases h1 with
    | intro Y' h2 => exact hInh X Y' Y h2.1 h2.2.1 h2.2.2 hNE hAll

theorem A2_iff_strongPSR_Ex (M : Model) (w0 : M.W) (hInh : GroundInheritance M w0) :
    M.AxA2 w0 ↔ StrongPSR_Ex M w0 :=
  ⟨A2_to_strongPSR_Ex M w0, strongPSR_Ex_to_A2 M w0 hInh⟩

-- La herencia es indispensable para (d): en M_whole sólo la pluralidad TOTAL
-- {a,b} tiene fundamento; vale el PSR proposicional fuerte sobre ExProps, A1 y
-- A3, pero falla A2 (y falla la herencia). OJO: hay igualmente un necesario (u).
def M_whole : Model where
  W := W3
  R := fun _ _ => True
  D := D3
  E := E3
  G := fun w X Y => w = .w0 ∧ (∀ x, X x ↔ x = .u) ∧ (∀ y, Y y ↔ (y = .a ∨ y = .b))

theorem inheritance_needed :
    StrongPSR_Ex M_whole .w0 ∧ M_whole.AxA1 .w0 ∧ M_whole.AxA3 ∧
    ¬ M_whole.AxA2 .w0 ∧ ¬ GroundInheritance M_whole .w0 := by
  have hS : StrongPSR_Ex M_whole .w0 := by
    intro Y _ hAll
    refine ⟨fun x => x = .u, fun y => y = .a ∨ y = .b, ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
      fun y _ => by cases y <;> exact trivial, ?_⟩
    intro v hv y hy
    have hc := hAll y hy
    cases y with
    | u =>
      exfalso
      cases hc.2 with
      | intro v' hv' => cases v' <;> exact hv'.2 trivial
    | a => exact hv .a (Or.inl rfl)
    | b => exact hv .b (Or.inr rfl)
  have hNA2 : ¬ M_whole.AxA2 .w0 := by
    intro h
    cases h (fun y => y = .a) ⟨.a, rfl⟩
        (fun y hy => by cases hy; exact ⟨trivial, .w2, trivial, fun h => h⟩) with
    | intro X hG =>
      have hb := (hG.2.2 .b).mpr (Or.inr rfl)
      cases hb
  refine ⟨hS, ⟨.a, trivial, .w2, trivial, fun h => h⟩, ?_, hNA2,
    fun hInh => hNA2 (strongPSR_Ex_to_A2 M_whole .w0 hInh hS)⟩
  intro w X Y hG
  cases hG.1
  refine ⟨⟨.u, (hG.2.1 .u).mpr rfl⟩, fun x _ => by cases x <;> exact trivial,
    fun y _ => by cases y <;> exact trivial, ?_⟩
  intro x hx hy
  have h1 := (hG.2.1 x).mp hx
  cases h1
  cases (hG.2.2 .u).mp hy with
  | inl h => cases h
  | inr h => cases h

-- ============================================================
-- 27. TRANSFERENCIA DE PRUSS AL NIVEL DE ENTIDADES
-- ============================================================
-- PSR débil proposicional IRRESTRICTO (sobre toda p : W → Prop) con Expl := ExplG
-- + herencia ⇒ cada pluralidad contingente tiene ¬¬-fundamento. Constructivo.
theorem pruss_to_A2_dn (M : Model) (w0 : M.W) (hInh : GroundInheritance M w0)
    (hWeak : ∀ p, PCont M.R w0 p → ∃ v, M.R w0 v ∧ ExplG M v p) :
    ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → ¬¬ ∃ X, M.G w0 X Y := by
  intro Y hNE hAll hNo
  apply pruss_weak_to_strong M.R (ExplG M) w0 (explG_factive M) (explG_dist M) hWeak
    (ExProp M Y) (exprop_contingent M w0 Y hNE hAll)
  intro hE
  cases hE with
  | intro X h1 =>
    cases h1 with
    | intro Y' h2 => exact hNo (hInh X Y' Y h2.1 h2.2.1 h2.2.2 hNE hAll)

-- Versión clásica: ⇒ A2.
theorem pruss_to_A2 (M : Model) (w0 : M.W) (hInh : GroundInheritance M w0)
    (hWeak : ∀ p, PCont M.R w0 p → ∃ v, M.R w0 v ∧ ExplG M v p) : M.AxA2 w0 :=
  fun Y hNE hAll => Classical.byContradiction (pruss_to_A2_dn M w0 hInh hWeak Y hNE hAll)

-- ⇒ (con A1 y A3) existe un fundamento necesario (vía 1b).
theorem pruss_to_necessary_ground (M : Model) (w0 : M.W) (hA1 : M.AxA1 w0) (hA3 : M.AxA3)
    (hInh : GroundInheritance M w0)
    (hWeak : ∀ p, PCont M.R w0 p → ∃ v, M.R w0 v ∧ ExplG M v p) :
    ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ u, X u) ∧ (∀ u, X u → M.NecEx w0 u) ∧
         M.Disjoint X (M.Cont w0) :=
  Model.theorem1b_pure_necessary_ground M w0 ⟨hA1, pruss_to_A2 M w0 hInh hWeak, hA3⟩

-- ============================================================
-- 28. LA SALIDA: PSR débil restringido a ExProps (contramodelo M_Pruss)
-- ============================================================
def WeakPSR_Ex (M : Model) (w : M.W) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → PCont M.R w (ExProp M Y) →
    ∃ v, M.R w v ∧ ExplG M v (ExProp M Y)

def oneP : Nat → Prop := fun y => y = 1

-- La proposición diagonal de Pruss para q = "1 existe".
def diagP : Nat → Prop :=
  fun w => ExProp M_Pruss oneP w ∧ ¬ ExplG M_Pruss w (ExProp M_Pruss oneP)

theorem m_pruss_noG1 : ∀ (X Y : Nat → Prop), ¬ M_Pruss.G (1 : Nat) X Y := by
  intro X Y hG
  cases hG.2.1 with
  | intro y hy =>
    have h := hG.2.2.1 y hy
    exact Nat.lt_irrefl 1 (Nat.lt_of_le_of_lt h.1 h.2)

theorem m_pruss_expl2 : ExplG M_Pruss (2 : Nat) (ExProp M_Pruss oneP) :=
  ⟨fun x : Nat => x = 2, oneP,
    ⟨fun _ => Iff.rfl, ⟨(1 : Nat), rfl⟩,
      fun y hy => by cases hy; exact ⟨Nat.le_refl 1, by decide⟩, by decide⟩,
    fun y hy => by cases hy; exact ⟨Nat.le_refl 1, by decide⟩,
    fun _ h => h⟩

-- RESULTADO: con el PSR débil restringido a proposiciones existenciales (las
-- únicas que el puente traduce a G), valen S5 (pruss_S5_countermodel), A3, la
-- factividad/distribución de ExplG, y aun así: no hay necesario, falla el PSR
-- fuerte para "1 existe", y la proposición diagonal de Pruss es contingente,
-- nunca explicada y NO es una ExProp de ninguna pluralidad.
theorem restricted_weakPSR_escape :
    (∀ w : Nat, WeakPSR_Ex M_Pruss w) ∧ M_Pruss.AxA3 ∧
    (∀ w : Nat, ¬ ∃ z, M_Pruss.NecEx w z) ∧
    PCont M_Pruss.R (1 : Nat) (ExProp M_Pruss oneP) ∧
    ¬ ExplG M_Pruss (1 : Nat) (ExProp M_Pruss oneP) ∧
    PCont M_Pruss.R (1 : Nat) diagP ∧
    (∀ v : Nat, ¬ ExplG M_Pruss v diagP) ∧
    (∀ Y : Nat → Prop, ¬ ∀ w : Nat, diagP w ↔ ExProp M_Pruss Y w) := by
  have notE1 : ¬ ExplG M_Pruss (1 : Nat) (ExProp M_Pruss oneP) := by
    intro h
    cases h with
    | intro X h1 =>
      cases h1 with
      | intro Y h2 => exact m_pruss_noG1 X Y h2.1
  have ex1 : ExProp M_Pruss oneP (1 : Nat) :=
    fun y hy => by cases hy; exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  have diag1 : diagP (1 : Nat) := ⟨ex1, notE1⟩
  refine ⟨?_, m_pruss_A3, pruss_S5_countermodel.2.2.2.2.2.2.1,
    ⟨ex1, (0 : Nat), trivial, fun h => Nat.not_succ_le_zero 0 (h (1 : Nat) rfl).2⟩, notE1,
    ⟨diag1, (2 : Nat), trivial, fun h => h.2 m_pruss_expl2⟩, ?_, ?_⟩
  · intro w Y hNE hP
    refine ⟨w + 1, trivial, fun x : Nat => x = w + 1, Y,
      ⟨fun _ => Iff.rfl, hNE,
        fun y hy => ⟨(hP.1 y hy).1, Nat.lt_succ_of_le (hP.1 y hy).2⟩,
        Nat.succ_le_succ (Nat.zero_le w)⟩,
      fun y hy => ⟨(hP.1 y hy).1, Nat.le_succ_of_le (hP.1 y hy).2⟩, fun _ h => h⟩
  · intro v h
    have hf := explG_factive M_Pruss v diagP h
    exact hf.2 (explG_mono M_Pruss v diagP (ExProp M_Pruss oneP) (fun _ hu => hu.1) h)
  · intro Y hY
    have h1 : ExProp M_Pruss Y (1 : Nat) := (hY 1).mp diag1
    have h2 : ExProp M_Pruss Y (2 : Nat) :=
      fun y hy => ⟨(h1 y hy).1, Nat.le_trans (h1 y hy).2 (by decide)⟩
    exact ((hY 2).mpr h2).2 m_pruss_expl2

-- Coherencia con §24: como ExplG es factiva y distributiva, el PSR débil
-- IRRESTRICTO falla en M_Pruss (lo fuerza pruss_self_refutation).
theorem m_pruss_unrestricted_weakPSR_fails :
    ¬ ∀ p : Nat → Prop, PCont M_Pruss.R (1 : Nat) p →
        ∃ v, M_Pruss.R (1 : Nat) v ∧ ExplG M_Pruss v p :=
  pruss_self_refutation M_Pruss.R (ExplG M_Pruss) (1 : Nat) (explG_factive M_Pruss)
    (explG_dist M_Pruss)
    ⟨ExProp M_Pruss oneP, restricted_weakPSR_escape.2.2.2.1,
      restricted_weakPSR_escape.2.2.2.2.1⟩

-- ============================================================
-- 29. ExProp NO ES REIFICACIÓN; PUENTE GENÉRICO ExplToGround
-- ============================================================
-- ExProp M Y : W → Prop vive en el tipo de las PROPOSICIONES (conjuntos de
-- mundos), nunca se inyecta en D. `cantor_no_reification` exige una inyección
-- (D → Prop) → D; aquí no hay ninguna: ExProp ni siquiera es inyectiva (abajo),
-- y su codominio es W → Prop, no D. La estratificación de §15 se respeta.
theorem exprop_not_reification :
    (∀ w : W3, ExProp M3 (fun x => x = D3.u) w ↔ ExProp M3 (fun _ => False) w) ∧
    ¬ ∀ x : D3, (x = D3.u ↔ False) := by
  refine ⟨fun w => ⟨fun _ y hy => hy.elim, fun _ y hy => ?_⟩, fun h => (h .u).mp rfl⟩
  have h : y = D3.u := hy
  cases h
  cases w <;> exact trivial

-- Puente (hipótesis, no axioma): explicar la existencia de una pluralidad
-- contingente exige que la pluralidad tenga fundamento G.
def ExplToGround (M : Model) (Expl : M.W → (M.W → Prop) → Prop) (w0 : M.W) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) →
    Expl w0 (ExProp M Y) → ∃ X, M.G w0 X Y

-- Puente inverso: lo fundamentado (en w0) tiene su existencia explicada.
def GroundToExpl (M : Model) (Expl : M.W → (M.W → Prop) → Prop) (w0 : M.W) : Prop :=
  ∀ X Y, M.G w0 X Y → Expl w0 (ExProp M Y)

theorem inheritance_gives_bridge (M : Model) (w0 : M.W) (hInh : GroundInheritance M w0) :
    ExplToGround M (ExplG M) w0 := by
  intro Y hNE hAll hE
  cases hE with
  | intro X h1 =>
    cases h1 with
    | intro Y' h2 => exact hInh X Y' Y h2.1 h2.2.1 h2.2.2 hNE hAll

theorem explG_groundToExpl (M : Model) (w0 : M.W) (hA3 : M.AxA3) :
    GroundToExpl M (ExplG M) w0 :=
  fun X Y hG => ⟨X, Y, hG, (hA3 w0 X Y hG).2.2.1, fun _ h => h⟩

-- Pruss + puente ⇒ ¬¬-A2, para CUALQUIER Expl y CUALQUIER R (sin S5). 0 axiomas.
theorem pruss_bridge_derives_A2_dn (M : Model) (w0 : M.W)
    (Expl : M.W → (M.W → Prop) → Prop)
    (hFact : ∀ w p, Expl w p → p w)
    (hDist : ∀ w (p q : M.W → Prop), Expl w (fun u => p u ∧ q u) → Expl w p)
    (hWeak : ∀ p, PCont M.R w0 p → ∃ v, M.R w0 v ∧ Expl v p)
    (hBr : ExplToGround M Expl w0) :
    ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → ¬¬ ∃ X, M.G w0 X Y := by
  intro Y hNE hAll hNo
  exact pruss_weak_to_strong M.R Expl w0 hFact hDist hWeak (ExProp M Y)
    (exprop_contingent M w0 Y hNE hAll) (fun hE => hNo (hBr Y hNE hAll hE))

theorem pruss_bridge_derives_A2 (M : Model) (w0 : M.W)
    (Expl : M.W → (M.W → Prop) → Prop)
    (hFact : ∀ w p, Expl w p → p w)
    (hDist : ∀ w (p q : M.W → Prop), Expl w (fun u => p u ∧ q u) → Expl w p)
    (hWeak : ∀ p, PCont M.R w0 p → ∃ v, M.R w0 v ∧ Expl v p)
    (hBr : ExplToGround M Expl w0) : M.AxA2 w0 :=
  fun Y hNE hAll => Classical.byContradiction
    (pruss_bridge_derives_A2_dn M w0 Expl hFact hDist hWeak hBr Y hNE hAll)

-- Cadena completa: Pruss + puente + A1 + A3 ⇒ núcleo ⇒ 1b ⇒ 2a ⇒ capa ST.
theorem pruss_bridge_chain (M : Model) (w0 : M.W)
    (Expl : M.W → (M.W → Prop) → Prop)
    (hFact : ∀ w p, Expl w p → p w)
    (hDist : ∀ w (p q : M.W → Prop), Expl w (fun u => p u ∧ q u) → Expl w p)
    (hWeak : ∀ p, PCont M.R w0 p → ∃ v, M.R w0 v ∧ Expl v p)
    (hBr : ExplToGround M Expl w0) (hA1 : M.AxA1 w0) (hA3 : M.AxA3) :
    M.CoreAxioms w0 ∧
    (∃ X, M.G w0 X (M.Cont w0) ∧ (∃ u, X u) ∧ (∀ u, X u → M.NecEx w0 u) ∧
      M.Disjoint X (M.Cont w0)) ∧
    ¬ M.NecessitatingGrounding w0 ∧
    (∀ ST : M.W → M.D → Prop, STImpliesCont M w0 ST →
      ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ x, X x) ∧ ∀ x, X x → ¬ ST w0 x) := by
  have ax : M.CoreAxioms w0 :=
    ⟨hA1, pruss_bridge_derives_A2 M w0 Expl hFact hDist hWeak hBr, hA3⟩
  exact ⟨ax, Model.theorem1b_pure_necessary_ground M w0 ax,
    Model.theorem2a_no_necessitating_grounding M w0 ax,
    fun ST hST => ground_not_ST M w0 ax ST hST⟩

-- ============================================================
-- 30. CONSISTENCIA NO TRIVIAL Y EL "COLAPSO DE PRUSS"
-- ============================================================
-- Límite (constructivo): si hay ALGUNA verdad contingente en w0, las premisas
-- de Pruss fuerzan que TODA verdad en w0 (también las necesarias) esté
-- ¬¬-explicada en w0. La no-trivialidad sólo puede vivir en otros mundos.
theorem pruss_collapse_at_w0 {W : Type} (R : W → W → Prop)
    (Expl : W → (W → Prop) → Prop) (w0 : W)
    (hFact : ∀ w p, Expl w p → p w)
    (hDist : ∀ w (p q : W → Prop), Expl w (fun u => p u ∧ q u) → Expl w p)
    (hWeak : ∀ p, PCont R w0 p → ∃ v, R w0 v ∧ Expl v p)
    (hq : ∃ q, PCont R w0 q) : ∀ p : W → Prop, p w0 → ¬¬ Expl w0 p := by
  intro p hp hNo
  cases hq with
  | intro q hq =>
    have hc : PCont R w0 (fun u => p u ∧ q u) := by
      refine ⟨⟨hp, hq.1⟩, ?_⟩
      cases hq.2 with
      | intro v hv => exact ⟨v, hv.1, fun h => hv.2 h.2⟩
    exact pruss_weak_to_strong R Expl w0 hFact hDist hWeak _ hc (fun hE => hNo (hDist w0 p q hE))

-- Por tanto: PSR débil en TODO mundo + toda verdad... ⇒ Expl trivial: la
-- no-trivialidad global es IMPOSIBLE si el PSR débil vale en todos los mundos
-- y cada mundo tiene alguna verdad contingente. Constructivo.
theorem global_nontriviality_impossible {W : Type} (R : W → W → Prop)
    (Expl : W → (W → Prop) → Prop)
    (hFact : ∀ w p, Expl w p → p w)
    (hDist : ∀ w (p q : W → Prop), Expl w (fun u => p u ∧ q u) → Expl w p)
    (hWeakAll : ∀ w, ∀ p, PCont R w p → ∃ v, R w v ∧ Expl v p)
    (hContAll : ∀ w, ∃ q, PCont R w q) :
    ¬ ∃ w, ∃ p : W → Prop, p w ∧ ¬ Expl w p := by
  intro h
  cases h with
  | intro w h1 =>
    cases h1 with
    | intro p hp =>
      exact pruss_collapse_at_w0 R Expl w hFact hDist (hWeakAll w) (hContAll w) p hp.1 hp.2

-- Modelo no trivial más fuerte posible (dado el colapso): sobre M3.
-- ExplBy w e p: "en w, e explica p"; el explanans es siempre la proposición
-- necesaria "u existe", y sólo explica en el mundo actual w0.
def ExplBy3 (w : W3) (e p : W3 → Prop) : Prop :=
  w = .w0 ∧ p w ∧ ∀ v, e v ↔ ExProp M3 (fun x => x = D3.u) v

def Expl3' (w : W3) (p : W3 → Prop) : Prop := ∃ e, ExplBy3 w e p

theorem exprop_u_everywhere (v : W3) : ExProp M3 (fun x => x = D3.u) v := by
  intro y hy
  have h : y = D3.u := hy
  cases h
  cases v <;> exact trivial

theorem nontrivial_pruss_model :
    M3.CoreAxioms .w0 ∧
    (∀ w p, Expl3' w p → p w) ∧
    (∀ w (p q : W3 → Prop), Expl3' w (fun u => p u ∧ q u) → Expl3' w p) ∧
    (∀ p, PCont M3.R .w0 p → ∃ v, M3.R .w0 v ∧ Expl3' v p) ∧
    ExplToGround M3 Expl3' .w0 ∧ GroundToExpl M3 Expl3' .w0 ∧
    -- nadie contingente se explica a sí mismo
    (∀ w e p, ExplBy3 w e p → PCont M3.R w p → ¬ ∀ v, e v ↔ p v) ∧
    -- no trivialidad global
    (∃ w, ∃ p : W3 → Prop, p w ∧ ¬ Expl3' w p) := by
  refine ⟨m3_core, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w p h
    cases h with
    | intro e he => exact he.2.1
  · intro w p q h
    cases h with
    | intro e he => exact ⟨e, he.1, he.2.1.1, he.2.2⟩
  · intro p hp
    exact ⟨.w0, trivial, ExProp M3 (fun x => x = D3.u), rfl, hp.1, fun _ => Iff.rfl⟩
  · intro Y hNE hAll _
    exact m3_core.A2 Y hNE hAll
  · intro X Y hG
    exact ⟨ExProp M3 (fun x => x = D3.u), rfl, (m3_core.A3 .w0 X Y hG).2.2.1, fun _ => Iff.rfl⟩
  · intro w e p he hp hEq
    cases hp.2 with
    | intro v hv => exact hv.2 ((hEq v).mp ((he.2.2 v).mpr (exprop_u_everywhere v)))
  · refine ⟨.w1, fun _ => True, trivial, ?_⟩
    intro h
    cases h with
    | intro e he => cases he.1

-- ============================================================
-- 31. PRUSS RESTRINGIDO A ExProps NO DA A2 (contramodelo explícito)
-- ============================================================
def WeakPSR_ExOf (M : Model) (Expl : M.W → (M.W → Prop) → Prop) (w : M.W) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → PCont M.R w (ExProp M Y) →
    ∃ v, M.R w v ∧ Expl v (ExProp M Y)

theorem pruss_fails_if_restricted_to_ExProp :
    WeakPSR_ExOf M_Pruss (ExplG M_Pruss) (1 : Nat) ∧
    (∀ (w : Nat) (p : Nat → Prop), ExplG M_Pruss w p → p w) ∧
    (∀ (w : Nat) (p q : Nat → Prop), ExplG M_Pruss w (fun u => p u ∧ q u) → ExplG M_Pruss w p) ∧
    ExplToGround M_Pruss (ExplG M_Pruss) (1 : Nat) ∧
    M_Pruss.AxA1 (1 : Nat) ∧ M_Pruss.AxA3 ∧
    ¬ M_Pruss.AxA2 (1 : Nat) ∧ ¬ ∃ z, M_Pruss.NecEx (1 : Nat) z := by
  refine ⟨restricted_weakPSR_escape.1 1, explG_factive M_Pruss, explG_dist M_Pruss, ?_,
    pruss_S5_countermodel.2.2.2.2.2.1, pruss_S5_countermodel.2.2.2.2.1,
    pruss_S5_countermodel.2.2.2.2.2.2.2, pruss_S5_countermodel.2.2.2.2.2.2.1 1⟩
  intro Y _ _ hE
  cases hE with
  | intro X h1 =>
    cases h1 with
    | intro Y' h2 => exact (m_pruss_noG1 X Y' h2.1).elim

-- ============================================================
-- 32. EL SER NO CAUSADO (incausado: ninguna pluralidad lo fundamenta)
-- ============================================================
-- Ruta A (unicidad): núcleo + NoCGN + NoBrute ⇒ el único necesario u es el
-- fundamento de Cont y nada fundamenta {u}.
theorem uncaused_routeA (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hNoCGN : M.NoContingentGroundsNecessary w0)
    (hNoMult : M.NoBruteNecessaryMultiplicity w0) :
    ∃ u, M.NecEx w0 u ∧ (∀ v, M.NecEx w0 v → v = u) ∧
      (∀ X, M.G w0 X (M.Cont w0) → ∀ x, X x ↔ x = u) ∧
      ∀ Z, ¬ M.G w0 Z (fun x => x = u) := by
  cases Model.layer_derived_global_uniqueness M w0 ax hNoCGN hNoMult with
  | intro u hu =>
    refine ⟨u, hu.1, hu.2.1, hu.2.2, ?_⟩
    intro Z hG
    have hA3 := ax.A3 w0 Z _ hG
    cases hA3.1 with
    | intro z hz =>
      have hNz := hNoCGN Z _ hG (fun y hy => by cases hy; exact hu.1) z hz
      exact hA3.2.2.2 z hz (hu.2.1 z hNz)

-- Elemento Acc-minimal entre los necesarios (clásico: Classical.em).
theorem acc_min_nec (M : Model) (w0 : M.W) (r : M.D → M.D → Prop) :
    ∀ y, Acc r y → M.NecEx w0 y → ∃ m, M.NecEx w0 m ∧ ∀ z, r z m → ¬ M.NecEx w0 z := by
  intro y hacc
  induction hacc with
  | intro y _ ih =>
    intro hNy
    cases Classical.em (∃ z, r z y ∧ M.NecEx w0 z) with
    | inl h =>
      cases h with
      | intro z hz => exact ih z hz.1 hz.2
    | inr h => exact ⟨y, hNy, fun z hz hn => h ⟨z, hz, hn⟩⟩

-- Ruta B (buena fundación, SIN NoBrute): núcleo + NoCGN + WF(inducedSG) ⇒
-- hay un necesario no causado.
theorem uncaused_routeB (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hNoCGN : M.NoContingentGroundsNecessary w0)
    (hWF : WellFounded (inducedSG M w0)) :
    ∃ u, M.NecEx w0 u ∧ ∀ Z, ¬ M.G w0 Z (fun x => x = u) := by
  cases Model.theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    cases hX.2.1 with
    | intro x hx =>
      cases acc_min_nec M w0 (inducedSG M w0) x (hWF.apply x) (hX.2.2.1 x hx) with
      | intro m hm =>
        refine ⟨m, hm.1, fun Z hG => ?_⟩
        have hA3 := ax.A3 w0 Z _ hG
        cases hA3.1 with
        | intro z hz =>
          have hNz := hNoCGN Z _ hG (fun y hy => by cases hy; exact hm.1) z hz
          exact hm.2 z ⟨Z, fun x => x = m, hG, hz, rfl⟩ hNz

theorem necEx_not_cont (M : Model) (w0 : M.W) (u : M.D) (h : M.NecEx w0 u) :
    ¬ M.Cont w0 u := by
  intro hC
  cases hC.2 with
  | intro v hv => exact hv.2 (h.2 v hv.1)

-- Maestro A (con §23 ST): un único necesario, fundamento de toda la
-- contingencia, no causado y no espaciotemporal.
theorem uncaused_master_A (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hNoCGN : M.NoContingentGroundsNecessary w0)
    (hNoMult : M.NoBruteNecessaryMultiplicity w0)
    (ST : M.W → M.D → Prop) (hST : STImpliesCont M w0 ST) :
    ∃ u, M.NecEx w0 u ∧ (∀ v, M.NecEx w0 v → v = u) ∧
      (∀ X, M.G w0 X (M.Cont w0) → ∀ x, X x ↔ x = u) ∧
      (∀ Z, ¬ M.G w0 Z (fun x => x = u)) ∧ ¬ M.Cont w0 u ∧ ¬ ST w0 u := by
  cases uncaused_routeA M w0 ax hNoCGN hNoMult with
  | intro u hu =>
    exact ⟨u, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, necEx_not_cont M w0 u hu.1,
      fun hs => necEx_not_cont M w0 u hu.1 (hST u hs)⟩

-- Maestro B: núcleo + NoCGN + WF + ST ⇒ necesario no causado no espaciotemporal.
-- OJO: Ruta B NO dice que ese u sea (parte de) el fundamento de Cont.
theorem uncaused_master_B (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hNoCGN : M.NoContingentGroundsNecessary w0)
    (hWF : WellFounded (inducedSG M w0))
    (ST : M.W → M.D → Prop) (hST : STImpliesCont M w0 ST) :
    ∃ u, M.NecEx w0 u ∧ (∀ Z, ¬ M.G w0 Z (fun x => x = u)) ∧ ¬ ST w0 u := by
  cases uncaused_routeB M w0 ax hNoCGN hWF with
  | intro u hu =>
    exact ⟨u, hu.1, hu.2, fun hs => necEx_not_cont M w0 u hu.1 (hST u hs)⟩

-- Las premisas de ambas rutas son satisfacibles (M3).
theorem m3_inducedSG_wf : WellFounded (inducedSG M3 .w0) := by
  have accu : Acc (inducedSG M3 .w0) D3.u := Acc.intro _ (fun x hx => by
    cases hx with
    | intro X h =>
      cases h with
      | intro Y h => exact absurd rfl (h.1.2.2 .u h.2.2).2)
  exact WellFounded.intro (fun y => Acc.intro y (fun x hx => by
    cases hx with
    | intro X h =>
      cases h with
      | intro Y h =>
        have hx' : x = D3.u := (h.1.1 x).mp h.2.1
        cases hx'
        exact accu))

theorem uncaused_premises_consistent :
    M3.CoreAxioms .w0 ∧ M3.NoContingentGroundsNecessary .w0 ∧
    M3.NoBruteNecessaryMultiplicity .w0 ∧ WellFounded (inducedSG M3 .w0) :=
  ⟨m3_core, m3_all_layers.2.2.2.1, m3_all_layers.2.2.2.2, m3_inducedSG_wf⟩

-- ============================================================
-- 33. RECÍPROCO DE §16: contingencia FINITA + PSR_fin ⇒ fundamento necesario
-- ============================================================
-- Si Cont w0 es exactamente una lista finita l, A1 + A3 + PSR_fin dan un
-- fundamento de l cuyos miembros son constructivamente necesarios. 0 axiomas.
theorem fin_cover_necessary_ground (M : Model) (w0 : M.W) (hA1 : M.AxA1 w0) (hA3 : M.AxA3)
    (hFin : PSR_fin M w0) (l : List M.D) (hCover : ∀ y, M.Cont w0 y ↔ y ∈ l) :
    ∃ X, M.G w0 X (fun y => y ∈ l) ∧ (∃ x, X x) ∧
      ∀ x, X x → M.NecExConstructive w0 x ∧ ¬ M.Cont w0 x := by
  have hNE : ∃ y, y ∈ l := by
    cases hA1 with
    | intro x hx => exact ⟨x, (hCover x).mp hx⟩
  cases hFin l hNE (fun y hy => (hCover y).mpr hy) with
  | intro X hG =>
    have h3 := hA3 w0 X _ hG
    refine ⟨X, hG, h3.1, fun x hx => ?_⟩
    have hEx := h3.2.1 x hx
    have hnc : ¬ M.Cont w0 x := fun hc => h3.2.2.2 x hx ((hCover x).mp hc)
    exact ⟨⟨hEx, fun v hRv hNot => hnc ⟨hEx, v, hRv, hNot⟩⟩, hnc⟩

-- Versión clásica: G w0 X (Cont w0) literal (funext+propext) y NecEx fuerte.
theorem fin_cover_necessary_ground_classical (M : Model) (w0 : M.W) (hA1 : M.AxA1 w0)
    (hA3 : M.AxA3) (hFin : PSR_fin M w0) (l : List M.D)
    (hCover : ∀ y, M.Cont w0 y ↔ y ∈ l) :
    ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ x, X x) ∧ ∀ x, X x → M.NecEx w0 x := by
  have hEq : M.Cont w0 = fun y => y ∈ l := funext fun y => propext (hCover y)
  cases fin_cover_necessary_ground M w0 hA1 hA3 hFin l hCover with
  | intro X hX =>
    refine ⟨X, hEq ▸ hX.1, hX.2.1, fun x hx => ?_⟩
    have h := (hX.2.2 x hx).1
    exact ⟨h.1, fun v hRv => Classical.byContradiction (h.2 v hRv)⟩

-- ============================================================
-- 34. ST → Cont DERIVADO de la dependencia de la variedad espaciotemporal
-- ============================================================
-- Todo lo espaciotemporal en w0 existe en w0 y depende existencialmente de la
-- variedad st (no existe sin ella).
def STDependsOn (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D) : Prop :=
  ∀ x, ST w0 x → M.E w0 x ∧ ∀ v, M.E v x → M.E v st

-- Si la variedad es contingente, todo lo espaciotemporal lo es. Constructivo.
theorem st_implies_cont_derived (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hDep : STDependsOn M w0 ST st) (hst : M.Cont w0 st) : STImpliesCont M w0 ST := by
  intro x hx
  have h := hDep x hx
  cases hst.2 with
  | intro v hv => exact ⟨h.1, v, hv.1, fun hE => hv.2 (h.2 v hE)⟩

theorem ground_not_ST_derived (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (ST : M.W → M.D → Prop) (st : M.D) (hDep : STDependsOn M w0 ST st)
    (hst : M.Cont w0 st) :
    ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ x, X x) ∧ ∀ x, X x → ¬ ST w0 x :=
  ground_not_ST M w0 ax ST (st_implies_cont_derived M w0 ST st hDep hst)

-- Independencia: la dependencia sola no basta; en M3 con st := u (variedad
-- NECESARIA) vale la dependencia y falla ST → Cont.
theorem indep_st_manifold :
    M3.CoreAxioms .w0 ∧ STDependsOn M3 .w0 ST_m3 .u ∧ M3.NecEx .w0 .u ∧
    ¬ STImpliesCont M3 .w0 ST_m3 := by
  refine ⟨m3_core, ?_, ⟨trivial, fun v _ => by cases v <;> exact trivial⟩, indep_ST.2.1⟩
  intro x hx
  have h : x = D3.u := hx
  cases h
  exact ⟨trivial, fun _ h => h⟩

-- ############################################################
-- v3.4 — CAUSAL FINITISM, CONTEO, ESPACIOTIEMPO POR PARTES, ENCIERRO
-- ############################################################

-- ============================================================
-- 35. GRIM REAPER (Benardete / Pruss) Y FINITISMO CAUSAL
-- ============================================================
-- Segadores indexados por Nat; el segador n+1 actúa ANTES que n (pasado sin
-- primer elemento). Regla local: n dispara ⇔ ninguno anterior disparó.
def GRRule (f : Nat → Prop) : Prop := ∀ n, f n ↔ ∀ m, n < m → ¬ f m

-- Ninguna asignación satisface la regla en la cadena infinita. 0 axiomas.
theorem grim_reaper_inconsistent : ¬ ∃ f : Nat → Prop, GRRule f := by
  intro h
  cases h with
  | intro f hf =>
    have noFire : ∀ n, ¬ f n := by
      intro n hn
      have hall := (hf n).mp hn
      apply hall (n + 1) (Nat.lt_succ_self n)
      apply (hf (n + 1)).mpr
      intro m hm
      exact hall m (Nat.lt_trans (Nat.lt_succ_self n) hm)
    exact noFire 0 ((hf 0).mpr (fun m _ => noFire m))

-- En toda cadena FINITA (n < N) hay asignación consistente: dispara el más
-- temprano (N-1). 0 axiomas.
theorem grim_reaper_finite_consistent (N : Nat) :
    ∃ f : Nat → Prop, ∀ n, n < N → (f n ↔ ∀ m, n < m → m < N → ¬ f m) := by
  cases N with
  | zero => exact ⟨fun _ => False, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ k =>
    refine ⟨fun n => n = k, fun n hn => ⟨?_, ?_⟩⟩
    · intro hnk m hm hmk _
      have h1 : n < m := hm
      rw [hnk] at h1
      exact Nat.lt_irrefl k (Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hmk))
    · intro hall
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with
      | inl hlt => exact absurd rfl (hall k hlt (Nat.lt_succ_self k))
      | inr heq => exact heq

-- Patchwork (recombinación) como HIPÓTESIS explícita: si es posible un pasado
-- infinito, es posible un mundo cuyo patrón de disparos sigue la regla local.
def Patchwork (W : Type) (InfPast : W → Prop) (fireAt : W → Nat → Prop) : Prop :=
  (∃ w, InfPast w) → ∃ w, GRRule (fireAt w)

theorem patchwork_no_infinite_past (W : Type) (InfPast : W → Prop)
    (fireAt : W → Nat → Prop) (hP : Patchwork W InfPast fireAt) : ¬ ∃ w, InfPast w := by
  intro h
  cases hP h with
  | intro w hw => exact grim_reaper_inconsistent ⟨fireAt w, hw⟩

-- Sin Patchwork el pasado infinito es consistente (y Patchwork falla).
theorem infinite_past_without_patchwork :
    (∃ w : Unit, (fun _ => True : Unit → Prop) w) ∧
    ¬ Patchwork Unit (fun _ => True) (fun _ _ => False) :=
  ⟨⟨(), trivial⟩, fun hP => patchwork_no_infinite_past Unit _ _ hP ⟨(), trivial⟩⟩

-- Versión sobre un orden causal r (r x y: "x es causa anterior de y").
def CausalPatchwork {α : Type} (r : α → α → Prop) : Prop :=
  (∃ s : Nat → α, ∀ n, r (s (n + 1)) (s n)) → ∃ f : Nat → Prop, GRRule f

theorem causal_no_descending_chain {α : Type} (r : α → α → Prop) (hP : CausalPatchwork r) :
    ¬ ∃ s : Nat → α, ∀ n, r (s (n + 1)) (s n) :=
  fun h => grim_reaper_inconsistent (hP h)

-- De "sin cadena descendente" a WellFounded: requiere elección dependiente
-- (Classical.choice). Es inevitable sin principio de elección.
theorem not_acc_step {α : Type} (r : α → α → Prop) (y : α) (h : ¬ Acc r y) :
    ∃ z, r z y ∧ ¬ Acc r z :=
  Classical.byContradiction fun hne =>
    h (Acc.intro y fun z hz => Classical.byContradiction fun hz' => hne ⟨z, hz, hz'⟩)

noncomputable def accChainStep {α : Type} (r : α → α → Prop)
    (p : {y : α // ¬ Acc r y}) : {y : α // ¬ Acc r y} :=
  ⟨Classical.choose (not_acc_step r p.1 p.2), (Classical.choose_spec (not_acc_step r p.1 p.2)).2⟩

noncomputable def accChain {α : Type} (r : α → α → Prop) (p : {y : α // ¬ Acc r y}) :
    Nat → {y : α // ¬ Acc r y}
  | 0 => p
  | n + 1 => accChainStep r (accChain r p n)

theorem accChain_desc {α : Type} (r : α → α → Prop) (p : {y : α // ¬ Acc r y}) (n : Nat) :
    r (accChain r p (n + 1)).1 (accChain r p n).1 :=
  (Classical.choose_spec (not_acc_step r (accChain r p n).1 (accChain r p n).2)).1

theorem wf_of_no_desc_chain {α : Type} (r : α → α → Prop)
    (h : ¬ ∃ s : Nat → α, ∀ n, r (s (n + 1)) (s n)) : WellFounded r :=
  ⟨fun x => Classical.byContradiction fun hx =>
    h ⟨fun n => (accChain r ⟨x, hx⟩ n).1, accChain_desc r ⟨x, hx⟩⟩⟩

-- Finitismo causal: Patchwork causal ⇒ orden causal bien fundado.
theorem causal_finitism {α : Type} (r : α → α → Prop) (hP : CausalPatchwork r) :
    WellFounded r :=
  wf_of_no_desc_chain r (causal_no_descending_chain r hP)

-- Sin Patchwork: orden causal con pasado infinito (n+1 antes que n).
theorem causal_patchwork_needed :
    (∃ s : Nat → Nat, ∀ n, (fun a b : Nat => a = b + 1) (s (n + 1)) (s n)) ∧
    ¬ CausalPatchwork (fun a b : Nat => a = b + 1) :=
  ⟨⟨fun n => n, fun _ => rfl⟩, fun hP => causal_no_descending_chain _ hP ⟨fun n => n, fun _ => rfl⟩⟩

theorem wf_sub {α : Type} {q r : α → α → Prop} (h : ∀ a b, q a b → r a b)
    (hw : WellFounded r) : WellFounded q :=
  ⟨fun a => by
    induction (hw.apply a) with
    | intro x _ ih => exact Acc.intro x (fun y hy => ih y (h y x hy))⟩

-- Conexión con v3.3: la premisa EXTRA imprescindible es que la fundamentación
-- inducida en w0 esté contenida en el orden causal r (GroundIsCausal).
-- Con ella: núcleo + NoCGN + Patchwork causal ⇒ necesario no causado (§32 ruta B).
-- NO conecta con `fin_cover_necessary_ground`: buena fundación ≠ finitud de Cont.
def CausalFin (M : Model) (w0 : M.W) (r : M.D → M.D → Prop) : Prop :=
  CausalPatchwork r ∧ ∀ x y, inducedSG M w0 x y → r x y

theorem uncaused_from_causal_finitism (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hNoCGN : M.NoContingentGroundsNecessary w0) (r : M.D → M.D → Prop)
    (hCF : CausalFin M w0 r) :
    ∃ u, M.NecEx w0 u ∧ ∀ Z, ¬ M.G w0 Z (fun x => x = u) :=
  uncaused_routeB M w0 ax hNoCGN (wf_sub hCF.2 (causal_finitism r hCF.1))

-- ============================================================
-- 36. LEMA DE CONTEO DE KOLMOGOROV (aritmética pura)
-- ============================================================
-- Cadenas de longitud n codificadas como x < 2^n; descripciones de longitud
-- < L codificadas como p < 2^L - 1 (hay exactamente 2^L - 1: `descriptions_count`).
-- dec : Nat → Nat es un decodificador ARBITRARIO.
def cntB : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, P => cntB n P + (if P n then 1 else 0)

def img (dec : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => false
  | D + 1, x => img dec D x || (dec D == x)

def geomSum : Nat → Nat
  | 0 => 0
  | L + 1 => geomSum L + 2 ^ L

-- Σ_{i<L} 2^i = 2^L - 1: número de cadenas binarias de longitud < L.
theorem descriptions_count (L : Nat) : geomSum L + 1 = 2 ^ L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show geomSum L + 2 ^ L + 1 = 2 ^ (L + 1)
    rw [Nat.pow_succ]
    omega

def allStrings : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allStrings n).map (false :: ·) ++ (allStrings n).map (true :: ·)

theorem allStrings_length (n : Nat) : (allStrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allStrings, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem cnt_false (N : Nat) : cntB N (fun _ => false) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [cntB, ih]

theorem cnt_or (N : Nat) (P Q : Nat → Bool) :
    cntB N (fun x => P x || Q x) ≤ cntB N P + cntB N Q := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [cntB]
    by_cases hp : P n = true <;> by_cases hq : Q n = true <;> simp [hp, hq] <;> omega

theorem cnt_eq (c N : Nat) :
    cntB N (fun x => c == x) ≤ 1 ∧ (N ≤ c → cntB N (fun x => c == x) = 0) := by
  induction N with
  | zero => exact ⟨Nat.zero_le 1, fun _ => rfl⟩
  | succ n ih =>
    simp only [cntB]
    by_cases h : (c == n) = true
    · have hc : c = n := Nat.eq_of_beq_eq_true h
      have h0 := ih.2 (Nat.le_of_eq hc.symm)
      refine ⟨?_, fun hle => ?_⟩
      · simp [h, h0]
      · omega
    · refine ⟨?_, fun hle => ?_⟩
      · simp [h]; exact ih.1
      · simp [h]; exact ih.2 (Nat.le_of_succ_le hle)

-- LEMA: a lo sumo D cadenas tienen descripción entre las D primeras.
theorem kolmogorov_counting (dec : Nat → Nat) (N D : Nat) : cntB N (img dec D) ≤ D := by
  induction D with
  | zero => exact Nat.le_of_eq (cnt_false N)
  | succ D ih =>
    calc cntB N (img dec (D + 1))
        = cntB N (fun x => img dec D x || (dec D == x)) := rfl
      _ ≤ cntB N (img dec D) + cntB N (fun x => dec D == x) := cnt_or N _ _
      _ ≤ D + 1 := Nat.add_le_add ih (cnt_eq (dec D) N).1

-- Cadenas de longitud n comprimibles a < n-k bits: menos de 2^(n-k).
theorem compressible_lt (dec : Nat → Nat) (n k : Nat) :
    cntB (2 ^ n) (img dec (2 ^ (n - k) - 1)) < 2 ^ (n - k) := by
  have h1 := kolmogorov_counting dec (2 ^ n) (2 ^ (n - k) - 1)
  have h2 : 0 < 2 ^ (n - k) := Nat.two_pow_pos _
  omega

-- Fracción comprimible < 2^-k  (cnt · 2^k < 2^n).
theorem compressible_fraction (dec : Nat → Nat) (n k : Nat) (hk : k ≤ n) :
    cntB (2 ^ n) (img dec (2 ^ (n - k) - 1)) * 2 ^ k < 2 ^ n := by
  have h1 := compressible_lt dec n k
  have h2 : 0 < 2 ^ k := Nat.two_pow_pos _
  have h3 : (cntB (2 ^ n) (img dec (2 ^ (n - k) - 1)) + 1) * 2 ^ k ≤ 2 ^ (n - k) * 2 ^ k :=
    Nat.mul_le_mul_right _ h1
  rw [← Nat.pow_add, Nat.sub_add_cancel hk, Nat.succ_mul] at h3
  omega

-- ESQUEMA DE PREMISA (NO es teorema metafísico): bajo la hipótesis de hecho
-- bruto con medida UNIFORME sobre los 2^n resultados ("NoSpecialPleading"),
-- la credencia en un resultado legaliforme (comprimible k bits) es la fracción
-- de conteo. El teorema sólo dice cuánto vale esa fracción; la premisa
-- (uniformidad) es negable y no se demuestra.
def UniformBruteCredence (dec : Nat → Nat) (n k : Nat) (cred : Nat × Nat) : Prop :=
  cred = (cntB (2 ^ n) (img dec (2 ^ (n - k) - 1)), 2 ^ n)

theorem brute_lawlike_credence_small (dec : Nat → Nat) (n k : Nat) (cred : Nat × Nat)
    (hk : k ≤ n) (h : UniformBruteCredence dec n k cred) : cred.1 * 2 ^ k < cred.2 := by
  rw [h]
  exact compressible_fraction dec n k hk
-- TU QUOQUE (honestidad): el fundamento necesario del núcleo NO necesita
-- (theorem2a_no_necessitating_grounding) y deja a Cont subdeterminada
-- (theorem2b_total_necessary_underdetermination): tampoco da explicación
-- CONTRASTIVA de por qué este patrón y no otro. El argumento de conteo, si
-- funciona contra el hecho bruto, funciona igual contra un fundamento no
-- necesitante sin medida privilegiada.

-- ============================================================
-- 37. ESPACIOTIEMPO POR PARTES
-- ============================================================
-- S existe en v sólo si existen sus partes (dependencia extensional).
def ExtensionalDep (M : Model) (S : M.D) : Prop :=
  ∀ v, M.E v S → ∀ p, M.Part p S → M.E v p

-- Lo localizado en S no existe sin S.
def LocatedDep (M : Model) (LocatedIn : M.D → M.D → Prop) (S : M.D) : Prop :=
  ∀ x v, LocatedIn x S → M.E v x → M.E v S

theorem composite_contingent (M : Model) (w0 : M.W) (S : M.D) (hExt : ExtensionalDep M S)
    (hE : M.E w0 S) (hp : ∃ p, M.Part p S ∧ M.Cont w0 p) : M.Cont w0 S := by
  cases hp with
  | intro p hp =>
    cases hp.2.2 with
    | intro v hv => exact ⟨hE, v, hv.1, fun hS => hv.2 (hExt v hS p hp.1)⟩

theorem located_contingent (M : Model) (w0 : M.W) (LocatedIn : M.D → M.D → Prop) (S : M.D)
    (hLoc : LocatedDep M LocatedIn S) (hS : M.Cont w0 S) (x : M.D)
    (hx : LocatedIn x S) (hE : M.E w0 x) : M.Cont w0 x := by
  cases hS.2 with
  | intro v hv => exact ⟨hE, v, hv.1, fun hEx => hv.2 (hLoc x v hx hEx)⟩

-- Maestro de la capa: partes contingentes ⇒ S contingente ⇒ el fundamento de
-- Cont no está localizado en S ni es S. Constructivo.
theorem spacetime_by_parts (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (S : M.D)
    (hExt : ExtensionalDep M S) (hES : M.E w0 S) (hpart : ∃ p, M.Part p S ∧ M.Cont w0 p)
    (LocatedIn : M.D → M.D → Prop) (hLoc : LocatedDep M LocatedIn S) :
    M.Cont w0 S ∧ ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ x, X x) ∧
      ∀ x, X x → ¬ LocatedIn x S ∧ x ≠ S := by
  have hS := composite_contingent M w0 S hExt hES hpart
  refine ⟨hS, ?_⟩
  cases Model.theorem1a_constructive_ground M w0 ax with
  | intro X hX =>
    refine ⟨X, hX.1, hX.2.1, fun x hx => ⟨fun hl => ?_, fun heq => ?_⟩⟩
    · exact hX.2.2.2 x hx (located_contingent M w0 LocatedIn S hLoc hS x hl (hX.2.2.1 x hx).1)
    · rw [heq] at hx
      exact hX.2.2.2 S hx hS

-- Independencia: "bloque rígido" (todas las partes necesarias). El núcleo vale,
-- S es necesario y es el ÚNICO fundamento de la contingencia.
inductive DB where | S | p1 | p2 | a | b

def EB : W3 → DB → Prop
  | .w1, .b => False
  | .w2, .a => False
  | _, _ => True

def MB : Model where
  W := W3
  R := fun _ _ => True
  D := DB
  E := EB
  G := fun w X Y => (∀ x, X x ↔ x = .S) ∧ (∃ y, Y y) ∧ (∀ y, Y y → EB w y ∧ (y = .a ∨ y = .b))
  Part := fun p s => s = .S ∧ (p = .p1 ∨ p = .p2)

theorem mb_cont_ab (y : DB) (h : MB.Cont .w0 y) : y = .a ∨ y = .b := by
  cases y with
  | a => exact Or.inl rfl
  | b => exact Or.inr rfl
  | S => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial
  | p1 => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial
  | p2 => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial

theorem indep_rigid_block :
    MB.CoreAxioms .w0 ∧ ExtensionalDep MB .S ∧ (∀ p, MB.Part p .S → MB.NecEx .w0 p) ∧
    MB.NecEx .w0 .S ∧ (∀ X, MB.G .w0 X (MB.Cont .w0) → ∀ x, X x ↔ x = .S) := by
  refine ⟨⟨⟨.a, trivial, .w2, trivial, fun h => h⟩, ?_, ?_⟩, ?_, ?_,
    ⟨trivial, fun v _ => by cases v <;> exact trivial⟩, fun X hG => hG.1⟩
  · intro Y hNE hAll
    exact ⟨fun x => x = .S, fun _ => Iff.rfl, hNE,
      fun y hy => ⟨(hAll y hy).1, mb_cont_ab y (hAll y hy)⟩⟩
  · intro w X Y hG
    refine ⟨⟨.S, (hG.1 .S).mpr rfl⟩, ?_, fun y hy => (hG.2.2 y hy).1, ?_⟩
    · intro x hx
      have h := (hG.1 x).mp hx
      rw [h]
      cases w <;> exact trivial
    · intro x hx hy
      have h := (hG.1 x).mp hx
      rw [h] at hy
      cases (hG.2.2 .S hy).2 with
      | inl e => cases e
      | inr e => cases e
  · intro v _ p hp
    cases hp.2 with
    | inl e => rw [e]; cases v <;> exact trivial
    | inr e => rw [e]; cases v <;> exact trivial
  · intro p hp
    cases hp.2 with
    | inl e => rw [e]; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
    | inr e => rw [e]; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩

-- ============================================================
-- 38. FUERA DEL NÚCLEO: Boltzmann / multiverso
-- ============================================================
-- Deliberadamente NO formalizado. Los argumentos de cerebros de Boltzmann y
-- de multiverso dependen de una medida sobre observadores/universos (el
-- "problema de la medida"), que no es una cuestión lógica del núcleo: cualquier
-- conclusión cambiaría al cambiar la medida, y el núcleo no fija ninguna.

-- ============================================================
-- 39. TEOREMA DEL ENCIERRO (lista de precios) Y SU MINIMALIDAD
-- ============================================================
def PFact (M : Model) (Expl : M.W → (M.W → Prop) → Prop) : Prop :=
  ∀ w p, Expl w p → p w
def PDist (M : Model) (Expl : M.W → (M.W → Prop) → Prop) : Prop :=
  ∀ w (p q : M.W → Prop), Expl w (fun u => p u ∧ q u) → Expl w p
def PWeak (M : Model) (Expl : M.W → (M.W → Prop) → Prop) (w0 : M.W) : Prop :=
  ∀ p, PCont M.R w0 p → ∃ v, M.R w0 v ∧ Expl v p
def BruteOrCF (M : Model) (w0 : M.W) (r : M.D → M.D → Prop) : Prop :=
  M.NoBruteNecessaryMultiplicity w0 ∨ CausalFin M w0 r

-- Conclusión: hay un fundamento de Cont cuyos miembros son necesarios y no
-- espaciotemporales, Y hay un necesario no causado y no espaciotemporal.
def EncierroTarget (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop :=
  (∃ X, M.G w0 X (M.Cont w0) ∧ (∃ x, X x) ∧ ∀ x, X x → M.NecEx w0 x ∧ ¬ ST w0 x) ∧
  (∃ u, M.NecEx w0 u ∧ (∀ Z, ¬ M.G w0 Z (fun x => x = u)) ∧ ¬ ST w0 u)

theorem encierro_master (M : Model) (w0 : M.W) (Expl : M.W → (M.W → Prop) → Prop)
    (ST : M.W → M.D → Prop) (r : M.D → M.D → Prop)
    (hA1 : M.AxA1 w0) (hA3 : M.AxA3) (hF : PFact M Expl) (hD : PDist M Expl)
    (hW : PWeak M Expl w0) (hB : ExplToGround M Expl w0) (hST : STImpliesCont M w0 ST)
    (hN : M.NoContingentGroundsNecessary w0) (hBC : BruteOrCF M w0 r) :
    EncierroTarget M w0 ST := by
  have ch := pruss_bridge_chain M w0 Expl hF hD hW hB hA1 hA3
  refine ⟨?_, ?_⟩
  · cases ch.2.1 with
    | intro X hX =>
      exact ⟨X, hX.1, hX.2.1, fun x hx => ⟨hX.2.2.1 x hx, fun hs => hX.2.2.2 x hx (hST x hs)⟩⟩
  · cases hBC with
    | inl hNB =>
      cases uncaused_master_A M w0 ch.1 hN hNB ST hST with
      | intro u hu => exact ⟨u, hu.1, hu.2.2.2.1, hu.2.2.2.2.2⟩
    | inr hCF =>
      exact uncaused_master_B M w0 ch.1 hN (wf_sub hCF.2 (causal_finitism r hCF.1)) ST hST

-- Forma disyuntiva (clásica): sin la conclusión, hay que pagar algún precio.
theorem encierro_disjunctive (M : Model) (w0 : M.W) (Expl : M.W → (M.W → Prop) → Prop)
    (ST : M.W → M.D → Prop) (r : M.D → M.D → Prop) (hT : ¬ EncierroTarget M w0 ST) :
    ¬ M.AxA1 w0 ∨ ¬ M.AxA3 ∨ ¬ PFact M Expl ∨ ¬ PDist M Expl ∨ ¬ PWeak M Expl w0 ∨
    ¬ ExplToGround M Expl w0 ∨ ¬ STImpliesCont M w0 ST ∨
    ¬ M.NoContingentGroundsNecessary w0 ∨ ¬ BruteOrCF M w0 r := by
  apply Classical.byContradiction
  intro hno
  apply hT
  apply encierro_master M w0 Expl ST r
  · exact Classical.byContradiction fun h => hno (Or.inl h)
  · exact Classical.byContradiction fun h => hno (Or.inr (Or.inl h))
  · exact Classical.byContradiction fun h => hno (Or.inr (Or.inr (Or.inl h)))
  · exact Classical.byContradiction fun h => hno (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Classical.byContradiction fun h =>
      hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Classical.byContradiction fun h =>
      hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Classical.byContradiction fun h =>
      hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Classical.byContradiction fun h =>
      hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Classical.byContradiction fun h =>
      hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))

-- Explicación "verdad en w0": satisface factividad, distribución y PSR débil
-- en w0; el puente se reduce a A2. Herramienta para los contramodelos.
def ExplAt (M : Model) (w0 : M.W) (w : M.W) (p : M.W → Prop) : Prop := w = w0 ∧ p w

theorem explAt_props (M : Model) (w0 : M.W) (hR : M.R w0 w0) :
    PFact M (ExplAt M w0) ∧ PDist M (ExplAt M w0) ∧ PWeak M (ExplAt M w0) w0 ∧
    (M.AxA2 w0 → ExplToGround M (ExplAt M w0) w0) :=
  ⟨fun _ _ h => h.2, fun _ _ _ h => ⟨h.1, h.2.1⟩, fun _ hp => ⟨w0, hR, rfl, hp.1⟩,
    fun hA2 Y hNE hAll _ => hA2 Y hNE hAll⟩

def STnone (M : Model) : M.W → M.D → Prop := fun _ _ => False

theorem stnone_ok (M : Model) (w0 : M.W) : STImpliesCont M w0 (STnone M) := fun _ h => h.elim

-- Familia MU: un único ente contingente (existe en w0, w1; no en w2).
def EU : W3 → Unit → Prop
  | .w2, _ => False
  | _, _ => True

def MU (g : W3 → (Unit → Prop) → (Unit → Prop) → Prop) : Model where
  W := W3
  R := fun _ _ => True
  D := Unit
  E := EU
  G := g

def MU0 : Model := MU (fun _ _ _ => False)

theorem mu_A1 (g : W3 → (Unit → Prop) → (Unit → Prop) → Prop) : (MU g).AxA1 .w0 :=
  ⟨(), trivial, .w2, trivial, fun h => h⟩

theorem mu_noNec (g : W3 → (Unit → Prop) → (Unit → Prop) → Prop) :
    ∀ z, ¬ (MU g).NecEx .w0 z := fun _ h => h.2 .w2 trivial

theorem w3_ne10 : W3.w1 ≠ W3.w0 := fun h => by cases h
theorem w3_ne01 : W3.w0 ≠ W3.w1 := fun h => by cases h

theorem mu_noBrute (g : W3 → (Unit → Prop) → (Unit → Prop) → Prop) :
    (MU g).NoBruteNecessaryMultiplicity .w0 := by
  intro Y hm _
  exfalso
  cases hm with
  | intro y1 h =>
    cases h with
    | intro y2 h =>
      apply h.2.2
      cases y1; cases y2; rfl

theorem mu_notTarget (g : W3 → (Unit → Prop) → (Unit → Prop) → Prop) (ST : W3 → Unit → Prop) :
    ¬ EncierroTarget (MU g) .w0 ST := by
  intro h
  cases h.2 with
  | intro u hu => exact mu_noNec g u hu.1

theorem mu0_base (r : Unit → Unit → Prop) :
    MU0.AxA1 .w0 ∧ MU0.AxA3 ∧ STImpliesCont MU0 .w0 (STnone MU0) ∧
    MU0.NoContingentGroundsNecessary .w0 ∧ BruteOrCF MU0 .w0 r ∧
    ¬ EncierroTarget MU0 .w0 (STnone MU0) :=
  ⟨mu_A1 _, fun _ _ _ h => h.elim, stnone_ok MU0 .w0, fun _ _ h => h.elim,
    Or.inl (mu_noBrute _), mu_notTarget _ _⟩

-- (i) ¬A1 es indispensable: todo necesario, nada contingente, G vacío.
def MN : Model where
  W := W3
  R := fun _ _ => True
  D := Unit
  E := fun _ _ => True
  G := fun _ _ _ => False

theorem cm_noA1 (r : Unit → Unit → Prop) :
    ¬ MN.AxA1 .w0 ∧ MN.AxA3 ∧ PFact MN (ExplAt MN .w0) ∧ PDist MN (ExplAt MN .w0) ∧
    PWeak MN (ExplAt MN .w0) .w0 ∧ ExplToGround MN (ExplAt MN .w0) .w0 ∧
    STImpliesCont MN .w0 (STnone MN) ∧ MN.NoContingentGroundsNecessary .w0 ∧
    BruteOrCF MN .w0 r ∧ ¬ EncierroTarget MN .w0 (STnone MN) := by
  have hNoC : ∀ y, ¬ MN.Cont .w0 y := fun _ hc => by
    cases hc.2 with
    | intro v hv => exact hv.2 trivial
  have hE := explAt_props MN .w0 trivial
  refine ⟨fun h => by cases h with | intro x hx => exact hNoC x hx,
    fun _ _ _ h => h.elim, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2 ?_, stnone_ok MN .w0,
    fun _ _ h => h.elim, Or.inl ?_, ?_⟩
  · intro Y hNE hAll
    cases hNE with
    | intro y hy => exact (hNoC y (hAll y hy)).elim
  · intro Y hm _
    exfalso
    cases hm with
    | intro y1 h =>
      cases h with
      | intro y2 h =>
        apply h.2.2
        cases y1; cases y2; rfl
  · intro h
    cases h.1 with
    | intro X hX => exact hX.1

-- (ii) ¬A3: autofundamentación (X = Y).
def MU_self : Model := MU (fun _ X Y => ∀ d, X d ↔ Y d)

theorem cm_noA3 (r : Unit → Unit → Prop) :
    MU_self.AxA1 .w0 ∧ ¬ MU_self.AxA3 ∧ PFact MU_self (ExplAt MU_self .w0) ∧
    PDist MU_self (ExplAt MU_self .w0) ∧ PWeak MU_self (ExplAt MU_self .w0) .w0 ∧
    ExplToGround MU_self (ExplAt MU_self .w0) .w0 ∧
    STImpliesCont MU_self .w0 (STnone MU_self) ∧ MU_self.NoContingentGroundsNecessary .w0 ∧
    BruteOrCF MU_self .w0 r ∧ ¬ EncierroTarget MU_self .w0 (STnone MU_self) := by
  have hE := explAt_props MU_self .w0 trivial
  refine ⟨mu_A1 _, ?_, hE.1, hE.2.1, hE.2.2.1,
    hE.2.2.2 (fun Y _ _ => ⟨Y, fun _ => Iff.rfl⟩), stnone_ok MU_self .w0, ?_,
    Or.inl (mu_noBrute _), mu_notTarget _ _⟩
  · intro h
    exact (h .w0 (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)).2.2.2 () trivial trivial
  · intro X Y hG hY x hx
    exact hY x ((hG x).mp hx)

-- (iii) ¬Fact: explicación no factiva (todo "explicado" en w1).
theorem cm_noFact (r : Unit → Unit → Prop) :
    ¬ PFact MU0 (fun w _ => w = .w1) ∧ PDist MU0 (fun w _ => w = .w1) ∧
    PWeak MU0 (fun w _ => w = .w1) .w0 ∧ ExplToGround MU0 (fun w _ => w = .w1) .w0 ∧
    MU0.AxA1 .w0 ∧ MU0.AxA3 ∧ STImpliesCont MU0 .w0 (STnone MU0) ∧
    MU0.NoContingentGroundsNecessary .w0 ∧ BruteOrCF MU0 .w0 r ∧
    ¬ EncierroTarget MU0 .w0 (STnone MU0) :=
  ⟨fun hF => hF .w1 (fun _ => False) rfl, fun _ _ _ h => h, fun _ _ => ⟨.w1, trivial, rfl⟩,
    fun _ _ _ hE => (w3_ne01 hE).elim, mu0_base r⟩

-- (iv) ¬Dist: en w0 sólo se explican verdades falsas en w1 (clásico: em).
def ExplD (w : W3) (p : W3 → Prop) : Prop := p w ∧ (w = .w0 → ¬ p .w1)

theorem cm_noDist (r : Unit → Unit → Prop) :
    PFact MU0 ExplD ∧ ¬ PDist MU0 ExplD ∧ PWeak MU0 ExplD .w0 ∧ ExplToGround MU0 ExplD .w0 ∧
    MU0.AxA1 .w0 ∧ MU0.AxA3 ∧ STImpliesCont MU0 .w0 (STnone MU0) ∧
    MU0.NoContingentGroundsNecessary .w0 ∧ BruteOrCF MU0 .w0 r ∧
    ¬ EncierroTarget MU0 .w0 (STnone MU0) := by
  refine ⟨fun _ _ h => h.1, ?_, ?_, ?_, mu0_base r⟩
  · intro hD
    have h := hD .w0 (fun w => EU w ()) (fun w => w = .w0)
      ⟨⟨trivial, rfl⟩, fun _ hc => w3_ne10 hc.2⟩
    exact h.2 rfl trivial
  · intro p hp
    cases Classical.em (p .w1) with
    | inl h1 => exact ⟨.w1, trivial, h1, fun h => (w3_ne10 h).elim⟩
    | inr h1 => exact ⟨.w0, trivial, hp.1, fun _ => h1⟩
  · intro Y _ _ hE
    exact (hE.2 rfl (fun _ _ => trivial)).elim

-- (v) ¬PSR débil: nada se explica.
theorem cm_noWeak (r : Unit → Unit → Prop) :
    PFact MU0 (fun _ _ => False) ∧ PDist MU0 (fun _ _ => False) ∧
    ¬ PWeak MU0 (fun _ _ => False) .w0 ∧ ExplToGround MU0 (fun _ _ => False) .w0 ∧
    MU0.AxA1 .w0 ∧ MU0.AxA3 ∧ STImpliesCont MU0 .w0 (STnone MU0) ∧
    MU0.NoContingentGroundsNecessary .w0 ∧ BruteOrCF MU0 .w0 r ∧
    ¬ EncierroTarget MU0 .w0 (STnone MU0) := by
  refine ⟨fun _ _ h => h.elim, fun _ _ _ h => h, ?_, fun _ _ _ h => h.elim, mu0_base r⟩
  intro hW
  cases hW (fun w => w = .w0) ⟨rfl, .w1, trivial, w3_ne10⟩ with
  | intro v hv => exact hv.2

-- (vi) ¬Puente: Expl = verdad, pero G vacío.
theorem cm_noBridge (r : Unit → Unit → Prop) :
    PFact MU0 (fun w p => p w) ∧ PDist MU0 (fun w p => p w) ∧
    PWeak MU0 (fun w p => p w) .w0 ∧ ¬ ExplToGround MU0 (fun w p => p w) .w0 ∧
    MU0.AxA1 .w0 ∧ MU0.AxA3 ∧ STImpliesCont MU0 .w0 (STnone MU0) ∧
    MU0.NoContingentGroundsNecessary .w0 ∧ BruteOrCF MU0 .w0 r ∧
    ¬ EncierroTarget MU0 .w0 (STnone MU0) := by
  refine ⟨fun _ _ h => h, fun _ _ _ h => h.1, fun _ hp => ⟨.w0, trivial, hp.1⟩, ?_, mu0_base r⟩
  intro hB
  cases hB (fun _ => True) ⟨(), trivial⟩ (fun _ _ => ⟨trivial, .w2, trivial, fun h => h⟩)
      (fun _ _ => trivial) with
  | intro X hX => exact hX

-- (vii) ¬(ST → Cont): M3 con ST = {u}; el fundamento necesario es espaciotemporal.
theorem cm_noST (r : D3 → D3 → Prop) :
    M3.AxA1 .w0 ∧ M3.AxA3 ∧ PFact M3 (ExplAt M3 .w0) ∧ PDist M3 (ExplAt M3 .w0) ∧
    PWeak M3 (ExplAt M3 .w0) .w0 ∧ ExplToGround M3 (ExplAt M3 .w0) .w0 ∧
    ¬ STImpliesCont M3 .w0 ST_m3 ∧ M3.NoContingentGroundsNecessary .w0 ∧
    BruteOrCF M3 .w0 r ∧ ¬ EncierroTarget M3 .w0 ST_m3 := by
  have hE := explAt_props M3 .w0 trivial
  refine ⟨m3_core.A1, m3_core.A3, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2 m3_core.A2, indep_ST.2.1,
    m3_all_layers.2.2.2.1, Or.inl m3_all_layers.2.2.2.2, ?_⟩
  intro h
  cases h.1 with
  | intro X hX =>
    cases hX.2.1 with
    | intro x hx => exact (hX.2.2 x hx).2 ((hX.1.1 x).mp hx)

-- (viii) ¬NoCGN: el contingente a fundamenta al necesario u.
def M3c : Model where
  W := W3
  R := fun _ _ => True
  D := D3
  E := E3
  G := fun w X Y => M3.G w X Y ∨
    (w = .w0 ∧ (∀ x, X x ↔ x = .a) ∧ (∀ y, Y y ↔ y = .u))

theorem m3c_nec_u (y : D3) (h : M3c.NecEx .w0 y) : y = .u := by
  cases y with
  | u => rfl
  | a => exact (h.2 .w2 trivial).elim
  | b => exact (h.2 .w1 trivial).elim

theorem cm_noNoCGN (r : D3 → D3 → Prop) :
    M3c.AxA1 .w0 ∧ M3c.AxA3 ∧ PFact M3c (ExplAt M3c .w0) ∧ PDist M3c (ExplAt M3c .w0) ∧
    PWeak M3c (ExplAt M3c .w0) .w0 ∧ ExplToGround M3c (ExplAt M3c .w0) .w0 ∧
    STImpliesCont M3c .w0 (STnone M3c) ∧ ¬ M3c.NoContingentGroundsNecessary .w0 ∧
    BruteOrCF M3c .w0 r ∧ ¬ EncierroTarget M3c .w0 (STnone M3c) := by
  have hE := explAt_props M3c .w0 trivial
  have hA2 : M3c.AxA2 .w0 := by
    intro Y hNE hAll
    cases m3_core.A2 Y hNE hAll with
    | intro X hX => exact ⟨X, Or.inl hX⟩
  have hGa : M3c.G .w0 (fun x => x = .a) (fun y => y = .u) :=
    Or.inr ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  refine ⟨m3_core.A1, ?_, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2 hA2, stnone_ok M3c .w0, ?_, ?_, ?_⟩
  · intro w X Y hG
    cases hG with
    | inl h => exact m3_core.A3 w X Y h
    | inr h =>
      cases h with
      | intro hw h =>
        cases hw
        refine ⟨⟨.a, (h.1 .a).mpr rfl⟩, fun x hx => ?_, fun y hy => ?_, fun x hx hy => ?_⟩
        · rw [(h.1 x).mp hx]; exact trivial
        · rw [(h.2 y).mp hy]; exact trivial
        · have e1 := (h.1 x).mp hx
          have e2 := (h.2 x).mp hy
          rw [e1] at e2
          cases e2
  · intro h
    have hn := h _ _ hGa (fun y hy => by
      have e : y = D3.u := hy
      rw [e]
      exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩) .a rfl
    exact hn.2 .w2 trivial
  · refine Or.inl ?_
    intro Y hm hAll
    exfalso
    cases hm with
    | intro y1 h =>
      cases h with
      | intro y2 h =>
        exact h.2.2 ((m3c_nec_u y1 (hAll y1 h.1)).trans (m3c_nec_u y2 (hAll y2 h.2.1)).symm)
  · intro h
    cases h.2 with
    | intro z hz =>
      have e := m3c_nec_u z hz.1
      rw [e] at hz
      exact hz.2.1 _ hGa

-- (ix) ¬(NoBrute ∨ CausalFin): dos necesarios que se fundamentan en ciclo.
inductive DC where | u1 | u2 | a

def EC : W2 → DC → Prop
  | .w1, .a => False
  | _, _ => True

def MC : Model where
  W := W2
  R := fun _ _ => True
  D := DC
  E := EC
  G := fun w X Y => w = .w0 ∧
    (((∀ x, X x ↔ x = .u1) ∧ (∀ y, Y y ↔ y = .a)) ∨
     ((∀ x, X x ↔ x = .u1) ∧ (∀ y, Y y ↔ y = .u2)) ∨
     ((∀ x, X x ↔ x = .u2) ∧ (∀ y, Y y ↔ y = .u1)))

theorem mc_cont (y : DC) (h : MC.Cont .w0 y) : y = .a := by
  cases y with
  | a => rfl
  | u1 => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial
  | u2 => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial

theorem mc_nec (y : DC) (h : y = .u1 ∨ y = .u2) : MC.NecEx .w0 y := by
  cases h with
  | inl e => rw [e]; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
  | inr e => rw [e]; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩

def nextC : DC → DC
  | .u1 => .u2
  | _ => .u1

def chainC : Nat → DC
  | 0 => .u1
  | n + 1 => nextC (chainC n)

theorem mc_step (x : DC) : inducedSG MC .w0 (nextC x) x := by
  cases x with
  | u1 => exact ⟨fun z => z = .u2, fun z => z = .u1,
      ⟨rfl, Or.inr (Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩)⟩, rfl, rfl⟩
  | u2 => exact ⟨fun z => z = .u1, fun z => z = .u2,
      ⟨rfl, Or.inr (Or.inl ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩)⟩, rfl, rfl⟩
  | a => exact ⟨fun z => z = .u1, fun z => z = .a,
      ⟨rfl, Or.inl ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩, rfl, rfl⟩

theorem cm_noBruteCF (r : DC → DC → Prop) :
    MC.AxA1 .w0 ∧ MC.AxA3 ∧ PFact MC (ExplAt MC .w0) ∧ PDist MC (ExplAt MC .w0) ∧
    PWeak MC (ExplAt MC .w0) .w0 ∧ ExplToGround MC (ExplAt MC .w0) .w0 ∧
    STImpliesCont MC .w0 (STnone MC) ∧ MC.NoContingentGroundsNecessary .w0 ∧
    ¬ BruteOrCF MC .w0 r ∧ ¬ EncierroTarget MC .w0 (STnone MC) := by
  have hE := explAt_props MC .w0 trivial
  have hA2 : MC.AxA2 .w0 := by
    intro Y hNE hAll
    refine ⟨fun x => x = .u1, rfl, Or.inl ⟨fun _ => Iff.rfl, fun y => ⟨fun hy => mc_cont y (hAll y hy), fun hy => ?_⟩⟩⟩
    rw [hy]
    cases hNE with
    | intro y0 h0 =>
      have e := mc_cont y0 (hAll y0 h0)
      rw [e] at h0
      exact h0
  refine ⟨⟨.a, trivial, .w1, trivial, fun h => h⟩, ?_, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2 hA2,
    stnone_ok MC .w0, ?_, ?_, ?_⟩
  · intro w X Y hG
    cases hG with
    | intro hw h =>
      cases hw
      have hJ : ∀ Z : DC → Prop, MC.JointEx .w0 Z := fun _ x _ => by cases x <;> exact trivial
      cases h with
      | inl h =>
        refine ⟨⟨.u1, (h.1 .u1).mpr rfl⟩, hJ X, hJ Y, fun x hx hy => ?_⟩
        have e1 := (h.1 x).mp hx
        have e2 := (h.2 x).mp hy
        rw [e1] at e2
        cases e2
      | inr h =>
        cases h with
        | inl h =>
          refine ⟨⟨.u1, (h.1 .u1).mpr rfl⟩, hJ X, hJ Y, fun x hx hy => ?_⟩
          have e1 := (h.1 x).mp hx
          have e2 := (h.2 x).mp hy
          rw [e1] at e2
          cases e2
        | inr h =>
          refine ⟨⟨.u2, (h.1 .u2).mpr rfl⟩, hJ X, hJ Y, fun x hx hy => ?_⟩
          have e1 := (h.1 x).mp hx
          have e2 := (h.2 x).mp hy
          rw [e1] at e2
          cases e2
  · intro X Y hG hY x hx
    cases hG with
    | intro _ h =>
      cases h with
      | inl h => exact ((hY .a ((h.2 .a).mpr rfl)).2 .w1 trivial).elim
      | inr h =>
        cases h with
        | inl h => exact mc_nec x (Or.inl ((h.1 x).mp hx))
        | inr h => exact mc_nec x (Or.inr ((h.1 x).mp hx))
  · intro h
    cases h with
    | inl hNB =>
      cases hNB (fun y => y = .u1 ∨ y = .u2)
          ⟨.u1, .u2, Or.inl rfl, Or.inr rfl, fun h => by cases h⟩ (fun y hy => mc_nec y hy) with
      | intro X hG =>
        cases hG.2 with
        | inl h => have e := (h.2 .u1).mp (Or.inl rfl); cases e
        | inr h =>
          cases h with
          | inl h => have e := (h.2 .u1).mp (Or.inl rfl); cases e
          | inr h => have e := (h.2 .u2).mp (Or.inr rfl); cases e
    | inr hCF =>
      exact grim_reaper_inconsistent
        (hCF.1 ⟨chainC, fun n => hCF.2 _ _ (mc_step (chainC n))⟩)
  · intro h
    cases h.2 with
    | intro u hu =>
      cases u with
      | u1 =>
        apply hu.2.1 (fun x => x = .u2)
        exact ⟨rfl, Or.inr (Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩)⟩
      | u2 =>
        apply hu.2.1 (fun x => x = .u1)
        exact ⟨rfl, Or.inr (Or.inl ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩)⟩
      | a => exact hu.1.2 .w1 trivial

-- ============================================================
-- 40. TRILEMA CONTRASTIVO
-- ============================================================
-- Ninguna metafísica conserva a la vez A1, A2+A3 y fundamentación
-- necesitante (explicación contrastiva). Versión ¬¬-estable: 0 axiomas.
theorem contrastive_trilemma_dn (M : Model) (w0 : M.W) :
    ¬ (M.AxA1 w0 ∧ M.AxA2 w0 ∧ M.AxA3 ∧ NecessitatingGroundingDN M w0) :=
  fun h => theorem2a_constructive M w0 ⟨h.1, h.2.1, h.2.2.1⟩ h.2.2.2

theorem contrastive_trilemma (M : Model) (w0 : M.W) :
    ¬ (M.AxA1 w0 ∧ M.AxA2 w0 ∧ M.AxA3 ∧ M.NecessitatingGrounding w0) :=
  fun h => Model.theorem2a_no_necessitating_grounding M w0 ⟨h.1, h.2.1, h.2.2.1⟩ h.2.2.2

-- Cada par es consistente (el trilema es genuino).
theorem contrastive_pairs_consistent :
    (M3.AxA1 .w0 ∧ M3.AxA2 .w0 ∧ M3.AxA3) ∧
    (MU0.AxA1 .w0 ∧ MU0.AxA3 ∧ MU0.NecessitatingGrounding .w0 ∧ ¬ MU0.AxA2 .w0) ∧
    (MN.AxA2 .w0 ∧ MN.AxA3 ∧ MN.NecessitatingGrounding .w0 ∧ ¬ MN.AxA1 .w0) := by
  refine ⟨⟨m3_core.A1, m3_core.A2, m3_core.A3⟩,
    ⟨mu_A1 _, fun _ _ _ h => h.elim, fun _ _ h => h.elim, ?_⟩,
    ⟨?_, fun _ _ _ h => h.elim, fun _ _ h => h.elim, (cm_noA1 (fun _ _ => False)).1⟩⟩
  · intro h
    cases h (fun _ => True) ⟨(), trivial⟩ (fun _ _ => ⟨trivial, .w2, trivial, fun h => h⟩) with
    | intro X hX => exact hX
  · intro Y hNE hAll
    cases hNE with
    | intro y hy =>
      cases (hAll y hy).2 with
      | intro v hv => exact (hv.2 trivial).elim

-- ############################################################
-- v3.5 — REFUERZO: premisas derivadas, mínimas, con teorema de coste
-- ############################################################

-- ============================================================
-- 42. RECOMBINACIÓN FINA (Lewis/Pruss) ⇒ mundo del Grim Reaper
-- ============================================================
-- Mecanismos LOCALES por ranura temporal n (n+1 es anterior a n).
inductive Mech where | grim | idle

def MechSat : Mech → Nat → (Nat → Prop) → Prop
  | .grim, n, f => f n ↔ ∀ m, n < m → ¬ f m
  | .idle, n, f => ¬ f n

structure PatchFrame where
  W : Type
  InfPast : W → Prop
  mech : W → Nat → Mech
  fire : W → Nat → Prop

-- Cada mundo obedece sus mecanismos locales.
def Lawful (F : PatchFrame) : Prop := ∀ w n, MechSat (F.mech w n) n (F.fire w)
-- El mecanismo m es localmente posible en cada ranura.
def LocallyPossible (F : PatchFrame) (m : Mech) : Prop := ∀ n, ∃ w, F.mech w n = m
-- Recombinación: si hay pasado infinito, toda asignación de mecanismos
-- localmente posibles se realiza conjuntamente en un mundo con pasado infinito.
def Recombination (F : PatchFrame) : Prop :=
  (∃ w, F.InfPast w) → ∀ a : Nat → Mech, (∀ n, ∃ w, F.mech w n = a n) →
    ∃ w, F.InfPast w ∧ ∀ n, F.mech w n = a n

-- Derivación: el antiguo `Patchwork` ya no es primitivo.
theorem fine_implies_patchwork (F : PatchFrame) (hL : Lawful F) (hR : Recombination F)
    (hLoc : LocallyPossible F .grim) : Patchwork F.W F.InfPast F.fire := by
  intro hInf
  cases hR hInf (fun _ => .grim) hLoc with
  | intro w hw =>
    refine ⟨w, fun n => ?_⟩
    have h := hL w n
    rw [hw.2 n] at h
    exact h

theorem fine_patchwork_no_infinite_past (F : PatchFrame) (hL : Lawful F)
    (hR : Recombination F) (hLoc : LocallyPossible F .grim) : ¬ ∃ w, F.InfPast w :=
  patchwork_no_infinite_past F.W F.InfPast F.fire (fine_implies_patchwork F hL hR hLoc)

-- Contramodelo del principio fino: mundo k = un único segador en la ranura k.
-- Leyes locales, pasado infinito y posibilidad local del segador valen;
-- la recombinación falla.
def mechF (k n : Nat) : Mech := if n = k then Mech.grim else Mech.idle

theorem mechF_eq (n : Nat) : mechF n n = Mech.grim := by simp [mechF]

theorem mechF_ne {k n : Nat} (h : ¬ n = k) : mechF k n = Mech.idle := by simp [mechF, h]

def FN : PatchFrame where
  W := Nat
  InfPast := fun _ => True
  mech := mechF
  fire := fun k n => n = k

theorem fn_lawful_nat (k n : Nat) : MechSat (mechF k n) n (fun m => m = k) := by
  by_cases h : n = k
  · rw [h, mechF_eq]
    show (k = k ↔ ∀ m, k < m → ¬ m = k)
    refine ⟨fun _ m hm e => ?_, fun _ => rfl⟩
    rw [e] at hm
    exact Nat.lt_irrefl _ hm
  · rw [mechF_ne h]
    exact h

theorem fn_lawful : Lawful FN := fn_lawful_nat

theorem recombination_countermodel :
    Lawful FN ∧ (∃ w, FN.InfPast w) ∧ LocallyPossible FN .grim ∧ ¬ Recombination FN :=
  ⟨fn_lawful, ⟨(0 : Nat), trivial⟩, fun n => ⟨n, mechF_eq n⟩,
    fun hR => fine_patchwork_no_infinite_past FN fn_lawful hR (fun n => ⟨n, mechF_eq n⟩)
      ⟨(0 : Nat), trivial⟩⟩

-- COSTE de negar la recombinación conservando pasado infinito: la
-- composibilidad de mecanismos deja de ser compacta (todo tramo finito es
-- consistente; el infinito no).
theorem recombination_denial_cost :
    (∀ N, ∃ f : Nat → Prop, ∀ n, n < N → (f n ↔ ∀ m, n < m → m < N → ¬ f m)) ∧
    ¬ ∃ f : Nat → Prop, ∀ n, MechSat .grim n f :=
  ⟨grim_reaper_finite_consistent, fun h => grim_reaper_inconsistent h⟩

-- ============================================================
-- 43. RUTA B FORTALECIDA: el no causado ES miembro de un fundamento de Cont
-- ============================================================
-- Miembros de algún fundamento de la contingencia.
def GM (M : Model) (w0 : M.W) (x : M.D) : Prop := ∃ X, M.G w0 X (M.Cont w0) ∧ X x

-- Corte (Fine, "Guide to Ground"): sustituir un miembro del fundamento por
-- un fundamento suyo sigue fundamentando Cont.
def Cut (M : Model) (w0 : M.W) : Prop :=
  ∀ (X Z : M.D → Prop) (x : M.D), M.G w0 X (M.Cont w0) → X x →
    M.G w0 Z (fun y => y = x) → M.G w0 (fun y => (X y ∧ y ≠ x) ∨ Z y) (M.Cont w0)

-- Finitismo causal DÉBIL: sólo la fundamentación de miembros de fundamentos
-- de Cont debe estar en el orden causal r.
def CFweak (M : Model) (w0 : M.W) (r : M.D → M.D → Prop) : Prop :=
  CausalPatchwork r ∧ ∀ z x, inducedSG M w0 z x → GM M w0 x → r z x

-- Unidad fundamentación–causalidad (Schaffer/Wilson) ⇒ versión débil.
theorem unity_gives_cfweak (M : Model) (w0 : M.W) (r : M.D → M.D → Prop)
    (hP : CausalPatchwork r) (hU : ∀ z x, inducedSG M w0 z x → r z x) : CFweak M w0 r :=
  ⟨hP, fun z x h _ => hU z x h⟩

theorem cf_gives_cfweak (M : Model) (w0 : M.W) (r : M.D → M.D → Prop)
    (h : CausalFin M w0 r) : CFweak M w0 r := unity_gives_cfweak M w0 r h.1 h.2

theorem acc_min_pred {α : Type} (r : α → α → Prop) (P : α → Prop) :
    ∀ y, Acc r y → P y → ∃ m, P m ∧ ∀ z, r z m → ¬ P z := by
  intro y hacc
  induction hacc with
  | intro y _ ih =>
    intro hPy
    cases Classical.em (∃ z, r z y ∧ P z) with
    | inl h =>
      cases h with
      | intro z hz => exact ih z hz.1 hz.2
    | inr h => exact ⟨y, hPy, fun z hz hp => h ⟨z, hz, hp⟩⟩

theorem gm_nec (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (x : M.D) (h : GM M w0 x) :
    M.NecEx w0 x := by
  cases h with
  | intro X hX =>
    have h3 := ax.A3 w0 X _ hX.1
    have hE := h3.2.1 x hX.2
    exact ⟨hE, fun v hv => Classical.byContradiction fun hn =>
      h3.2.2.2 x hX.2 ⟨hE, v, hv, hn⟩⟩

theorem gm_step (M : Model) (w0 : M.W) (_ax : M.CoreAxioms w0) (hCut : Cut M w0)
    (x : M.D) (hx : GM M w0 x) (Z : M.D → Prop) (hZ : M.G w0 Z (fun y => y = x))
    (z : M.D) (hz : Z z) : GM M w0 z := by
  cases hx with
  | intro X hX => exact ⟨_, hCut X Z x hX.1 hX.2 hZ, Or.inr hz⟩

-- Núcleo + Corte + CFweak ⇒ hay un miembro de un fundamento de Cont,
-- necesario y no causado. (No requiere NoCGN ni NoBrute.)
theorem routeB_strong (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (hCut : Cut M w0)
    (r : M.D → M.D → Prop) (hCF : CFweak M w0 r) :
    ∃ u, GM M w0 u ∧ M.NecEx w0 u ∧ ∀ Z, ¬ M.G w0 Z (fun y => y = u) := by
  have hwf : WellFounded (fun z x => inducedSG M w0 z x ∧ GM M w0 x) :=
    wf_sub (fun z x h => hCF.2 z x h.1 h.2) (causal_finitism r hCF.1)
  cases Model.theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    cases hX.2.1 with
    | intro x hx =>
      cases acc_min_pred _ (GM M w0) x (hwf.apply x) ⟨X, hX.1, hx⟩ with
      | intro m hm =>
        refine ⟨m, hm.1, gm_nec M w0 ax m hm.1, fun Z hZ => ?_⟩
        cases (ax.A3 w0 Z _ hZ).1 with
        | intro z hz =>
          exact hm.2 z ⟨⟨Z, fun y => y = m, hZ, hz, rfl⟩, hm.1⟩
            (gm_step M w0 ax hCut m hm.1 Z hZ z hz)

-- COSTE de negarlo (con Corte): regreso infinito de necesarios fundamentantes
-- dentro de GM, e imposibilidad de todo orden causal r con CFweak.
theorem gm_cause_step (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (hCut : Cut M w0)
    (hNo : ¬ ∃ u, GM M w0 u ∧ ∀ Z, ¬ M.G w0 Z (fun y => y = u)) (x : M.D) (hx : GM M w0 x) :
    ∃ z, GM M w0 z ∧ inducedSG M w0 z x := by
  have h1 : ∃ Z, M.G w0 Z (fun y => y = x) :=
    Classical.byContradiction fun h => hNo ⟨x, hx, fun Z hZ => h ⟨Z, hZ⟩⟩
  cases h1 with
  | intro Z hZ =>
    cases (ax.A3 w0 Z _ hZ).1 with
    | intro z hz => exact ⟨z, gm_step M w0 ax hCut x hx Z hZ z hz, Z, _, hZ, hz, rfl⟩

noncomputable def gmChain (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (hCut : Cut M w0)
    (hNo : ¬ ∃ u, GM M w0 u ∧ ∀ Z, ¬ M.G w0 Z (fun y => y = u))
    (p : {x : M.D // GM M w0 x}) : Nat → {x : M.D // GM M w0 x}
  | 0 => p
  | n + 1 =>
    let q := gmChain M w0 ax hCut hNo p n
    ⟨Classical.choose (gm_cause_step M w0 ax hCut hNo q.1 q.2),
      (Classical.choose_spec (gm_cause_step M w0 ax hCut hNo q.1 q.2)).1⟩

theorem uncaused_denial_cost (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (hCut : Cut M w0)
    (hNo : ¬ ∃ u, GM M w0 u ∧ ∀ Z, ¬ M.G w0 Z (fun y => y = u)) :
    (∃ s : Nat → M.D, ∀ n, GM M w0 (s n) ∧ M.NecEx w0 (s n) ∧
        inducedSG M w0 (s (n + 1)) (s n)) ∧
    ∀ r, ¬ CFweak M w0 r := by
  have hG : ∃ x, GM M w0 x := by
    cases Model.theorem1b_pure_necessary_ground M w0 ax with
    | intro X hX =>
      cases hX.2.1 with
      | intro x hx => exact ⟨x, X, hX.1, hx⟩
  have hgx : ∃ p : {x : M.D // GM M w0 x}, True := by
    cases hG with
    | intro x hx => exact ⟨⟨x, hx⟩, trivial⟩
  cases hgx with
  | intro p _ =>
    have desc : ∀ n, inducedSG M w0 (gmChain M w0 ax hCut hNo p (n + 1)).1
        (gmChain M w0 ax hCut hNo p n).1 := fun n =>
      (Classical.choose_spec (gm_cause_step M w0 ax hCut hNo
        (gmChain M w0 ax hCut hNo p n).1 (gmChain M w0 ax hCut hNo p n).2)).2
    refine ⟨⟨fun n => (gmChain M w0 ax hCut hNo p n).1, fun n =>
      ⟨(gmChain M w0 ax hCut hNo p n).2, gm_nec M w0 ax _ (gmChain M w0 ax hCut hNo p n).2,
        desc n⟩⟩, ?_⟩
    intro r hCF
    exact grim_reaper_inconsistent (hCF.1 ⟨fun n => (gmChain M w0 ax hCut hNo p n).1,
      fun n => hCF.2 _ _ (desc n) (gmChain M w0 ax hCut hNo p n).2⟩)

theorem wf_no_chain {α : Type} (r : α → α → Prop) (hw : WellFounded r) :
    ¬ ∃ s : Nat → α, ∀ n, r (s (n + 1)) (s n) := by
  intro h
  cases h with
  | intro s hs =>
    have key : ∀ x, Acc r x → ∀ n, s n = x → False := by
      intro x hx
      induction hx with
      | intro x _ ih =>
        intro n hn
        apply ih (s (n + 1)) ?_ (n + 1) rfl
        rw [← hn]
        exact hs n
    exact key (s 0) (hw.apply _) 0 rfl

-- Corte es indispensable: MD (u2 → u1 → a). Núcleo, WF, CFweak (r := inducedSG),
-- NoCGN valen; Corte falla; ningún miembro de un fundamento de Cont es no causado.
def MD : Model where
  W := W2
  R := fun _ _ => True
  D := DC
  E := EC
  G := fun w X Y => w = .w0 ∧
    (((∀ x, X x ↔ x = .u1) ∧ (∀ y, Y y ↔ y = .a)) ∨
     ((∀ x, X x ↔ x = .u2) ∧ (∀ y, Y y ↔ y = .u1)))

theorem md_cont (y : DC) (h : MD.Cont .w0 y) : y = .a := by
  cases y with
  | a => rfl
  | u1 => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial
  | u2 => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial

theorem md_cont_a : MD.Cont .w0 .a := ⟨trivial, .w1, trivial, fun h => h⟩

theorem md_core : MD.CoreAxioms .w0 := by
  refine ⟨⟨.a, md_cont_a⟩, ?_, ?_⟩
  · intro Y hNE hAll
    refine ⟨fun x => x = .u1, rfl, Or.inl ⟨fun _ => Iff.rfl, fun y => ⟨fun hy => md_cont y (hAll y hy), fun hy => ?_⟩⟩⟩
    rw [hy]
    cases hNE with
    | intro y0 h0 =>
      have e := md_cont y0 (hAll y0 h0)
      rw [e] at h0
      exact h0
  · intro w X Y hG
    cases hG with
    | intro hw h =>
      cases hw
      have hJ : ∀ Z : DC → Prop, MD.JointEx .w0 Z := fun _ x _ => by cases x <;> exact trivial
      cases h with
      | inl h =>
        refine ⟨⟨.u1, (h.1 .u1).mpr rfl⟩, hJ X, hJ Y, fun x hx hy => ?_⟩
        have e1 := (h.1 x).mp hx
        have e2 := (h.2 x).mp hy
        rw [e1] at e2
        cases e2
      | inr h =>
        refine ⟨⟨.u2, (h.1 .u2).mpr rfl⟩, hJ X, hJ Y, fun x hx hy => ?_⟩
        have e1 := (h.1 x).mp hx
        have e2 := (h.2 x).mp hy
        rw [e1] at e2
        cases e2

theorem md_wf : WellFounded (inducedSG MD .w0) := by
  have acc2 : Acc (inducedSG MD .w0) DC.u2 := Acc.intro _ (fun z hz => by
    cases hz with
    | intro X h =>
      cases h with
      | intro Y h =>
        cases h.1.2 with
        | inl g => have e := (g.2 .u2).mp h.2.2; cases e
        | inr g => have e := (g.2 .u2).mp h.2.2; cases e)
  have acc1 : Acc (inducedSG MD .w0) DC.u1 := Acc.intro _ (fun z hz => by
    cases hz with
    | intro X h =>
      cases h with
      | intro Y h =>
        cases h.1.2 with
        | inl g => have e := (g.2 .u1).mp h.2.2; cases e
        | inr g =>
          have e := (g.1 z).mp h.2.1
          rw [e]
          exact acc2)
  have acca : Acc (inducedSG MD .w0) DC.a := Acc.intro _ (fun z hz => by
    cases hz with
    | intro X h =>
      cases h with
      | intro Y h =>
        cases h.1.2 with
        | inl g =>
          have e := (g.1 z).mp h.2.1
          rw [e]
          exact acc1
        | inr g => have e := (g.2 .a).mp h.2.2; cases e)
  exact ⟨fun y => by cases y <;> assumption⟩

theorem md_gm (u : DC) (h : GM MD .w0 u) : u = .u1 := by
  cases h with
  | intro X hX =>
    cases hX.1.2 with
    | inl g => exact (g.1 u).mp hX.2
    | inr g => have e := (g.2 .a).mp md_cont_a; cases e

theorem routeB_gap_needed :
    MD.CoreAxioms .w0 ∧ WellFounded (inducedSG MD .w0) ∧ CFweak MD .w0 (inducedSG MD .w0) ∧
    MD.NoContingentGroundsNecessary .w0 ∧ ¬ Cut MD .w0 ∧
    ¬ ∃ u, GM MD .w0 u ∧ ∀ Z, ¬ MD.G .w0 Z (fun y => y = u) := by
  have hG1 : MD.G .w0 (fun x => x = .u1) (MD.Cont .w0) :=
    ⟨rfl, Or.inl ⟨fun _ => Iff.rfl, fun y => ⟨md_cont y, fun e => by rw [e]; exact md_cont_a⟩⟩⟩
  have hG2 : MD.G .w0 (fun x => x = .u2) (fun y => y = .u1) :=
    ⟨rfl, Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩
  refine ⟨md_core, md_wf, ⟨fun h => (wf_no_chain _ md_wf h).elim, fun _ _ h _ => h⟩, ?_, ?_, ?_⟩
  · intro X Y hG hY x hx
    have hnec : ∀ c : DC, c = .u1 ∨ c = .u2 → MD.NecEx .w0 c := fun c hc => by
      cases hc with
      | inl e => rw [e]; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
      | inr e => rw [e]; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
    cases hG.2 with
    | inl g => exact ((hY .a ((g.2 .a).mpr rfl)).2 .w1 trivial).elim
    | inr g => exact hnec x (Or.inr ((g.1 x).mp hx))
  · intro hCut
    have h := hCut _ _ .u1 hG1 rfl hG2
    cases h.2 with
    | inl g =>
      have e := (g.1 .u2).mp (Or.inr rfl)
      cases e
    | inr g =>
      have e := (g.2 .a).mp md_cont_a
      cases e
  · intro h
    cases h with
    | intro u hu =>
      have e := md_gm u hu.1
      rw [e] at hu
      exact hu.2 _ hG2

-- ============================================================
-- 44. FRAGMENTO MÍNIMO DEL PSR DÉBIL Y PRECIO DE FITCH
-- ============================================================
-- Diagonal de Pruss para la ExProp de Y.
def DiagEx (M : Model) (Y : M.D → Prop) : M.W → Prop :=
  fun w => ExProp M Y w ∧ ¬ ExplG M w (ExProp M Y)

-- Fitch: para ExplG (factiva y distributiva por definición) la diagonal de
-- CUALQUIER q es inexplicable en TODO mundo. 0 axiomas.
theorem fitch_unexplainable (M : Model) (q : M.W → Prop) (v : M.W) :
    ¬ ExplG M v (fun u => q u ∧ ¬ ExplG M u q) :=
  fun h => (explG_factive M v _ h).2 (explG_dist M v q _ h)

-- Fragmento mínimo: PSR débil SÓLO para diagonales de ExProps contingentes.
def WeakPSR_Diag (M : Model) (w0 : M.W) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) →
    PCont M.R w0 (DiagEx M Y) → ∃ v, M.R w0 v ∧ ExplG M v (DiagEx M Y)

-- Resultado honesto: ese fragmento "débil" EQUIVALE (0 axiomas) al PSR fuerte
-- ¬¬ sobre ExProps contingentes. El PSR débil no es más barato que el fuerte
-- en el único fragmento que hace trabajo.
theorem diag_iff_strong_dn (M : Model) (w0 : M.W) :
    WeakPSR_Diag M w0 ↔
      ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → ¬¬ ExplG M w0 (ExProp M Y) := by
  constructor
  · intro h Y hNE hAll hNo
    have hc0 := exprop_contingent M w0 Y hNE hAll
    have hc : PCont M.R w0 (DiagEx M Y) := by
      refine ⟨⟨hc0.1, hNo⟩, ?_⟩
      cases hc0.2 with
      | intro v hv => exact ⟨v, hv.1, fun hd => hv.2 hd.1⟩
    cases h Y hNE hAll hc with
    | intro v hv => exact fitch_unexplainable M _ v hv.2
  · intro h Y hNE hAll hc
    exact (h Y hNE hAll hc.1.2).elim

theorem diag_PSR_to_A2_dn (M : Model) (w0 : M.W) (hInh : GroundInheritance M w0)
    (hD : WeakPSR_Diag M w0) :
    ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → ¬¬ ∃ X, M.G w0 X Y :=
  fun Y hNE hAll hNo => (diag_iff_strong_dn M w0).mp hD Y hNE hAll
    (fun hE => hNo (inheritance_gives_bridge M w0 hInh Y hNE hAll hE))

theorem diag_PSR_to_A2 (M : Model) (w0 : M.W) (hInh : GroundInheritance M w0)
    (hD : WeakPSR_Diag M w0) : M.AxA2 w0 :=
  fun Y hNE hAll => Classical.byContradiction (diag_PSR_to_A2_dn M w0 hInh hD Y hNE hAll)

theorem diag_of_A2 (M : Model) (w0 : M.W) (hA2 : M.AxA2 w0) (hA3 : M.AxA3) :
    WeakPSR_Diag M w0 := by
  intro Y hNE hAll hc
  exfalso
  apply hc.1.2
  cases hA2 Y hNE hAll with
  | intro X hX => exact ⟨X, Y, hX, (hA3 w0 X Y hX).2.2.1, fun _ h => h⟩

theorem inheritance_of_A2 (M : Model) (w0 : M.W) (hA2 : M.AxA2 w0) : GroundInheritance M w0 :=
  fun _ _ Y0 _ _ _ hNE hAll => hA2 Y0 hNE hAll

-- PRECIO DE FITCH: con el puente, si A2 falla hay una verdad contingente
-- (la diagonal de una pluralidad contingente) inexplicable en TODO mundo.
theorem fitch_price (M : Model) (w0 : M.W) (hInh : GroundInheritance M w0)
    (hNA2 : ¬ M.AxA2 w0) :
    ∃ Y : M.D → Prop, (∃ y, Y y) ∧ (∀ y, Y y → M.Cont w0 y) ∧
      PCont M.R w0 (DiagEx M Y) ∧ ∀ v, ¬ ExplG M v (DiagEx M Y) := by
  apply Classical.byContradiction
  intro hNo
  apply hNA2
  intro Y hNE hAll
  apply Classical.byContradiction
  intro hNG
  have hNE' : ¬ ExplG M w0 (ExProp M Y) :=
    fun hE => hNG (inheritance_gives_bridge M w0 hInh Y hNE hAll hE)
  have hc0 := exprop_contingent M w0 Y hNE hAll
  apply hNo
  refine ⟨Y, hNE, hAll, ⟨⟨hc0.1, hNE'⟩, ?_⟩, fun v => fitch_unexplainable M _ v⟩
  cases hc0.2 with
  | intro v hv => exact ⟨v, hv.1, fun hd => hv.2 hd.1⟩

-- ============================================================
-- 45. PUENTE DERIVADO: hacer-verdadero (Correia) + recombinación humeana
-- ============================================================
-- Distribución plural: si Y está fundada, toda subpluralidad no vacía lo está.
def SubDist (M : Model) (w0 : M.W) : Prop :=
  ∀ (X Y Y0 : M.D → Prop), M.G w0 X Y → (∃ y, Y0 y) → (∀ y, Y0 y → Y y) → ∃ X', M.G w0 X' Y0

-- Relevancia del hacedor de verdad para existenciales contingentes.
def ExRelevance (M : Model) (w0 : M.W) : Prop :=
  ∀ (Y Y0 : M.D → Prop), Makes M Y (ExProp M Y0) → (∀ y, Y0 y → M.Cont w0 y) → ∀ y, Y0 y → Y y

-- Recombinación humeana de existencia (principio del propio humeano): un
-- contingente y puede faltar mientras existe cualquier pluralidad que no lo contiene.
def HumeanRecomb (M : Model) (w0 : M.W) : Prop :=
  ∀ (y : M.D) (Y : M.D → Prop), M.Cont w0 y → ¬ Y y → ∃ v, M.R w0 v ∧ M.JointEx v Y ∧ ¬ M.E v y

theorem relevance_from_hume (M : Model) (w0 : M.W) (hH : HumeanRecomb M w0) :
    ExRelevance M w0 := by
  intro Y Y0 hMk hAll y hy
  apply Classical.byContradiction
  intro hny
  cases hH y Y (hAll y hy) hny with
  | intro v hv => exact hv.2.2 (hMk v hv.2.1 y hy)

theorem inheritance_from_truthmaking (M : Model) (w0 : M.W) (hS : SubDist M w0)
    (hR : ExRelevance M w0) : GroundInheritance M w0 :=
  fun X Y Y0 hG _ hMk hNE hAll => hS X Y Y0 hG hNE (hR Y Y0 hMk hAll)

theorem bridge_from_hume (M : Model) (w0 : M.W) (hS : SubDist M w0) (hH : HumeanRecomb M w0) :
    ExplToGround M (ExplG M) w0 :=
  inheritance_gives_bridge M w0 (inheritance_from_truthmaking M w0 hS (relevance_from_hume M w0 hH))

-- COSTE: quien niega la herencia pero acepta la distribución plural debe
-- negar su propia recombinación humeana.
theorem inheritance_denial_cost (M : Model) (w0 : M.W) (hS : SubDist M w0)
    (hN : ¬ GroundInheritance M w0) : ¬ HumeanRecomb M w0 :=
  fun hH => hN (inheritance_from_truthmaking M w0 hS (relevance_from_hume M w0 hH))

-- M3 satisface la recombinación humeana (el principio es consistente con el núcleo).
theorem m3_humean_recomb : HumeanRecomb M3 .w0 := by
  intro y Y hc hny
  cases y with
  | u => exfalso; cases hc.2 with | intro v hv => cases v <;> exact hv.2 trivial
  | a =>
    refine ⟨.w2, trivial, fun z hz => ?_, fun h => h⟩
    cases z with
    | u => exact trivial
    | a => exact (hny hz).elim
    | b => exact trivial
  | b =>
    refine ⟨.w1, trivial, fun z hz => ?_, fun h => h⟩
    cases z with
    | u => exact trivial
    | a => exact trivial
    | b => exact (hny hz).elim

-- ============================================================
-- 46. NoCGN DERIVADO (dependencia de lo fundado respecto de su fundamento)
-- ============================================================
-- GDG: en todo mundo accesible donde existe lo fundado, existe su fundamento.
def GDG (M : Model) (w0 : M.W) : Prop :=
  ∀ X Y, M.G w0 X Y → ∀ v, M.R w0 v → M.JointEx v Y → M.JointEx v X

theorem noCGN_of_GDG (M : Model) (w0 : M.W) (hA3 : M.AxA3) (h : GDG M w0) :
    M.NoContingentGroundsNecessary w0 :=
  fun X Y hG hY x hx =>
    ⟨(hA3 w0 X Y hG).2.1 x hx, fun v hv => h X Y hG v hv (fun y hy => (hY y hy).2 v hv) x hx⟩

-- COSTE de negar NoCGN: hay un mundo accesible donde lo fundado (necesario)
-- existe y un miembro de su fundamento no ("fundado sin fundamento").
theorem noCGN_denial_cost (M : Model) (w0 : M.W) (hA3 : M.AxA3) (X Y : M.D → Prop)
    (hG : M.G w0 X Y) (hY : ∀ y, Y y → M.NecEx w0 y) (x : M.D) (hx : X x)
    (hnx : ¬ M.NecEx w0 x) : ∃ v, M.R w0 v ∧ M.JointEx v Y ∧ ¬ M.E v x := by
  apply Classical.byContradiction
  intro hNo
  apply hnx
  refine ⟨(hA3 w0 X Y hG).2.1 x hx, fun v hv => Classical.byContradiction fun hn => ?_⟩
  exact hNo ⟨v, hv, fun y hy => (hY y hy).2 v hv, hn⟩

-- ============================================================
-- 47. ENCIERRO v3.5: lista MÍNIMA de 5 precios + coste de cada uno
-- ============================================================
def STPrem (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D) : Prop :=
  STDependsOn M w0 ST st ∧ M.Cont w0 st

def UncausedClause (M : Model) (w0 : M.W) (r : M.D → M.D → Prop) : Prop :=
  (GDG M w0 ∧ M.NoBruteNecessaryMultiplicity w0) ∨ (Cut M w0 ∧ CFweak M w0 r)

-- Conclusión reforzada: el no causado es MIEMBRO de un fundamento de Cont.
def Target35 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop :=
  (∃ X, M.G w0 X (M.Cont w0) ∧ (∃ x, X x) ∧ ∀ x, X x → M.NecEx w0 x ∧ ¬ ST w0 x) ∧
  (∃ u, GM M w0 u ∧ M.NecEx w0 u ∧ (∀ Z, ¬ M.G w0 Z (fun y => y = u)) ∧ ¬ ST w0 u)

-- A1 ya no es premisa: la contingencia de la variedad la implica.
theorem encierro_v35 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (r : M.D → M.D → Prop)
    (hA3 : M.AxA3) (hST : STPrem M w0 ST st) (hD : WeakPSR_Diag M w0)
    (hInh : GroundInheritance M w0) (hU : UncausedClause M w0 r) : Target35 M w0 ST := by
  have ax : M.CoreAxioms w0 := ⟨⟨st, hST.2⟩, diag_PSR_to_A2 M w0 hInh hD, hA3⟩
  have hSC := st_implies_cont_derived M w0 ST st hST.1 hST.2
  refine ⟨?_, ?_⟩
  · cases Model.theorem1b_pure_necessary_ground M w0 ax with
    | intro X hX =>
      exact ⟨X, hX.1, hX.2.1, fun x hx => ⟨hX.2.2.1 x hx, fun hs => hX.2.2.2 x hx (hSC x hs)⟩⟩
  · cases hU with
    | inl h =>
      cases uncaused_routeA M w0 ax (noCGN_of_GDG M w0 hA3 h.1) h.2 with
      | intro u hu =>
        cases Model.theorem1b_pure_necessary_ground M w0 ax with
        | intro X hX =>
          cases hX.2.1 with
          | intro x hx =>
            have hxu : x = u := (hu.2.2.1 X hX.1 x).mp hx
            rw [hxu] at hx
            exact ⟨u, ⟨X, hX.1, hx⟩, hu.1, hu.2.2.2,
              fun hs => necEx_not_cont M w0 u hu.1 (hSC u hs)⟩
    | inr h =>
      cases routeB_strong M w0 ax h.1 r h.2 with
      | intro u hu =>
        exact ⟨u, hu.1, hu.2.1, hu.2.2, fun hs => necEx_not_cont M w0 u hu.2.1 (hSC u hs)⟩

theorem encierro_v35_disjunctive (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (r : M.D → M.D → Prop) (hT : ¬ Target35 M w0 ST) :
    ¬ M.AxA3 ∨ ¬ STPrem M w0 ST st ∨ ¬ WeakPSR_Diag M w0 ∨ ¬ GroundInheritance M w0 ∨
    ¬ UncausedClause M w0 r := by
  apply Classical.byContradiction
  intro hno
  apply hT
  apply encierro_v35 M w0 ST st r
  · exact Classical.byContradiction fun h => hno (Or.inl h)
  · exact Classical.byContradiction fun h => hno (Or.inr (Or.inl h))
  · exact Classical.byContradiction fun h => hno (Or.inr (Or.inr (Or.inl h)))
  · exact Classical.byContradiction fun h => hno (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Classical.byContradiction fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr h))))

-- Costes de A3 y de la premisa ST.
-- A3: sin ella cabe la autofundamentación, y entonces ExplG explica toda
-- ExProp verdadera por sí misma (el PSR se vuelve vacío).
theorem a3_denial_cost (M : Model) (w0 : M.W) (hSelf : ∀ Y, M.G w0 Y Y) :
    ∀ Y, M.JointEx w0 Y → ExplG M w0 (ExProp M Y) :=
  fun Y hY => ⟨Y, Y, hSelf Y, hY, fun _ h => h⟩

-- ST: negar la contingencia de la variedad (manteniendo que existe) es
-- aceptar un espaciotiempo ¬¬-necesario (bloque rígido spinoziano).
theorem st_denial_cost (M : Model) (w0 : M.W) (st : M.D) (hE : M.E w0 st)
    (hN : ¬ M.Cont w0 st) : M.NecExConstructive w0 st :=
  ⟨hE, fun v hv hn => hN ⟨hE, v, hv, hn⟩⟩

-- ============================================================
-- 48. MUTANTES: cada precio eliminado ⇒ contramodelo compilado
-- ============================================================
def STall (M : Model) : M.W → M.D → Prop := fun _ _ => True

theorem mu_notTarget35 (g : W3 → (Unit → Prop) → (Unit → Prop) → Prop) (ST : W3 → Unit → Prop) :
    ¬ Target35 (MU g) .w0 ST := by
  intro h
  cases h.2 with
  | intro u hu => exact mu_noNec g u hu.2.1

theorem mu_stprem (g : W3 → (Unit → Prop) → (Unit → Prop) → Prop) :
    STPrem (MU g) .w0 (STall (MU g)) () :=
  ⟨fun x _ => ⟨by cases x; exact trivial, fun v h => by cases x; exact h⟩,
    ⟨trivial, .w2, trivial, fun h => h⟩⟩

-- K1: sin A3.
theorem mutant_noA3 (r : Unit → Unit → Prop) :
    ¬ MU_self.AxA3 ∧ STPrem MU_self .w0 (STall MU_self) () ∧ WeakPSR_Diag MU_self .w0 ∧
    GroundInheritance MU_self .w0 ∧ UncausedClause MU_self .w0 r ∧
    ¬ Target35 MU_self .w0 (STall MU_self) := by
  refine ⟨(cm_noA3 r).2.1, mu_stprem _, ?_, fun _ _ Y0 _ _ _ _ _ => ⟨Y0, fun _ => Iff.rfl⟩,
    Or.inl ⟨fun X Y hG _ _ hY x hx => hY x ((hG x).mp hx), mu_noBrute _⟩, mu_notTarget35 _ _⟩
  intro Y _ _ hc
  exfalso
  exact hc.1.2 ⟨Y, Y, fun _ => Iff.rfl, hc.1.1, fun _ h => h⟩

-- K2: sin la premisa ST (variedad necesaria: M3, ST = {u}).
theorem mutant_noST (r : D3 → D3 → Prop) :
    M3.AxA3 ∧ ¬ STPrem M3 .w0 ST_m3 .u ∧ WeakPSR_Diag M3 .w0 ∧ GroundInheritance M3 .w0 ∧
    UncausedClause M3 .w0 r ∧ ¬ Target35 M3 .w0 ST_m3 := by
  refine ⟨m3_core.A3, fun h => ?_, diag_of_A2 M3 .w0 m3_core.A2 m3_core.A3,
    inheritance_of_A2 M3 .w0 m3_core.A2, Or.inl ⟨?_, m3_all_layers.2.2.2.2⟩, ?_⟩
  · cases h.2.2 with
    | intro v hv => cases v <;> exact hv.2 trivial
  · intro X Y hG v _ _ x hx
    have e := (hG.1 x).mp hx
    rw [e]
    cases v <;> exact trivial
  · intro h
    cases h.1 with
    | intro X hX =>
      cases hX.2.1 with
      | intro x hx => exact (hX.2.2 x hx).2 ((hX.1.1 x).mp hx)

-- K3: sin el PSR diagonal (G vacío).
theorem mutant_noDiag (r : Unit → Unit → Prop) :
    MU0.AxA3 ∧ STPrem MU0 .w0 (STall MU0) () ∧ ¬ WeakPSR_Diag MU0 .w0 ∧
    GroundInheritance MU0 .w0 ∧ UncausedClause MU0 .w0 r ∧ ¬ Target35 MU0 .w0 (STall MU0) := by
  have noE : ∀ w p, ¬ ExplG MU0 w p := fun w p h => by
    cases h with
    | intro X h => cases h with | intro Y h => exact h.1
  refine ⟨fun _ _ _ h => h.elim, mu_stprem _, ?_, fun _ _ _ h => h.elim,
    Or.inl ⟨fun _ _ h => h.elim, mu_noBrute _⟩, mu_notTarget35 _ _⟩
  intro hD
  cases hD (fun _ => True) ⟨(), trivial⟩ (fun _ _ => ⟨trivial, .w2, trivial, fun h => h⟩)
      ⟨⟨fun _ _ => trivial, noE _ _⟩, .w2, trivial, fun h => h.1 () trivial⟩ with
  | intro v hv => exact noE _ _ hv.2

-- K4: sin herencia (MI: sólo la pluralidad {a,b} tiene fundamento g; todo contingente).
inductive DI where | g | a | b

def EI : W3 → DI → Prop
  | .w0, _ => True
  | .w1, .a => True
  | .w2, .b => True
  | _, _ => False

def MI : Model where
  W := W3
  R := fun _ _ => True
  D := DI
  E := EI
  G := fun w X Y => w = .w0 ∧ (∀ x, X x ↔ x = .g) ∧ (∀ y, Y y ↔ (y = .a ∨ y = .b))

theorem mi_noNec (y : DI) : ¬ MI.NecEx .w0 y := by
  intro h
  cases y with
  | g => exact h.2 .w1 trivial
  | a => exact h.2 .w2 trivial
  | b => exact h.2 .w1 trivial

theorem mi_ab_w0 (v : W3) (h : MI.JointEx v (fun y => y = .a ∨ y = .b)) : v = .w0 := by
  cases v with
  | w0 => rfl
  | w1 => exact (h .b (Or.inr rfl)).elim
  | w2 => exact (h .a (Or.inl rfl)).elim

theorem mutant_noInheritance (r : DI → DI → Prop) :
    MI.AxA3 ∧ STPrem MI .w0 (fun _ x => x = .a) .a ∧ WeakPSR_Diag MI .w0 ∧
    ¬ GroundInheritance MI .w0 ∧ UncausedClause MI .w0 r ∧
    ¬ Target35 MI .w0 (fun _ x => x = .a) := by
  have hJ : ∀ Z : DI → Prop, MI.JointEx .w0 Z := fun _ x _ => by cases x <;> exact trivial
  have hGab : MI.G .w0 (fun x => x = .g) (fun y => y = .a ∨ y = .b) :=
    ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  have hMk : ∀ Y0 : DI → Prop, Makes MI (fun y => y = .a ∨ y = .b) (ExProp MI Y0) := by
    intro Y0 v hv
    rw [mi_ab_w0 v hv]
    exact hJ Y0
  refine ⟨?_, ⟨fun x hx => ?_, trivial, .w2, trivial, fun h => h⟩, ?_, ?_, ?_, ?_⟩
  · intro w X Y hG
    cases hG with
    | intro hw h =>
      cases hw
      refine ⟨⟨.g, (h.1 .g).mpr rfl⟩, hJ X, hJ Y, fun x hx hy => ?_⟩
      have e1 := (h.1 x).mp hx
      rw [e1] at hy
      cases (h.2 .g).mp hy with
      | inl e => cases e
      | inr e => cases e
  · have e : x = DI.a := hx
    rw [e]
    exact ⟨trivial, fun _ h => h⟩
  · intro Y _ _ hc
    exfalso
    exact hc.1.2 ⟨_, _, hGab, hJ _, hMk Y⟩
  · intro hInh
    cases hInh _ _ (fun y => y = .g) hGab (hJ _) (hMk _) ⟨.g, rfl⟩
        (fun y hy => by
          have e : y = DI.g := hy
          rw [e]
          exact ⟨trivial, .w1, trivial, fun h => h⟩) with
    | intro X hX =>
      cases (hX.2.2 .g).mp rfl with
      | inl e => cases e
      | inr e => cases e
  · refine Or.inl ⟨?_, ?_⟩
    · intro X Y hG v _ hY
      have hv := mi_ab_w0 v (fun y hy => hY y ((hG.2.2 y).mpr hy))
      rw [hv]
      exact hJ X
    · intro Y hm hAll
      exfalso
      cases hm with
      | intro y1 h =>
        cases h with
        | intro y2 h => exact mi_noNec y1 (hAll y1 h.1)
  · intro h
    cases h.2 with
    | intro u hu => exact mi_noNec u hu.2.1

-- K5: sin la cláusula de no causado (MC: ciclo u1 ⇄ u2).
theorem mc_core : MC.CoreAxioms .w0 :=
  ⟨⟨.a, trivial, .w1, trivial, fun h => h⟩,
    by
      intro Y hNE hAll
      refine ⟨fun x => x = .u1, rfl, Or.inl ⟨fun _ => Iff.rfl, fun y => ⟨fun hy => mc_cont y (hAll y hy), fun hy => ?_⟩⟩⟩
      rw [hy]
      cases hNE with
      | intro y0 h0 =>
        have e := mc_cont y0 (hAll y0 h0)
        rw [e] at h0
        exact h0,
    (cm_noBruteCF (fun _ _ => False)).2.1⟩

theorem mc_cont_a : MC.Cont .w0 .a := ⟨trivial, .w1, trivial, fun h => h⟩

theorem mc_gm (u : DC) (h : GM MC .w0 u) : u = .u1 := by
  cases h with
  | intro X hX =>
    cases hX.1.2 with
    | inl g => exact (g.1 u).mp hX.2
    | inr g =>
      cases g with
      | inl g => have e := (g.2 .a).mp mc_cont_a; cases e
      | inr g => have e := (g.2 .a).mp mc_cont_a; cases e

theorem mutant_noUncaused (r : DC → DC → Prop) :
    MC.AxA3 ∧ STPrem MC .w0 (fun _ x => x = .a) .a ∧ WeakPSR_Diag MC .w0 ∧
    GroundInheritance MC .w0 ∧ ¬ UncausedClause MC .w0 r ∧
    ¬ Target35 MC .w0 (fun _ x => x = .a) := by
  have hG1 : MC.G .w0 (fun x => x = .u1) (MC.Cont .w0) :=
    ⟨rfl, Or.inl ⟨fun _ => Iff.rfl, fun y => ⟨mc_cont y, fun e => by rw [e]; exact mc_cont_a⟩⟩⟩
  have hG2 : MC.G .w0 (fun x => x = .u2) (fun y => y = .u1) :=
    ⟨rfl, Or.inr (Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩)⟩
  refine ⟨mc_core.A3, ⟨fun x hx => ?_, mc_cont_a⟩, diag_of_A2 MC .w0 mc_core.A2 mc_core.A3,
    inheritance_of_A2 MC .w0 mc_core.A2, ?_, ?_⟩
  · have e : x = DC.a := hx
    rw [e]
    exact ⟨trivial, fun _ h => h⟩
  · intro h
    cases h with
    | inl h => exact (cm_noBruteCF r).2.2.2.2.2.2.2.2.1 (Or.inl h.2)
    | inr h =>
      have hc := h.1 _ _ .u1 hG1 rfl hG2
      cases hc.2 with
      | inl g => have e := (g.1 .u2).mp (Or.inr rfl); cases e
      | inr g =>
        cases g with
        | inl g =>
          have e := mc_cont .u2 ((g.2 .u2).mpr rfl)
          cases e
        | inr g =>
          have e := mc_cont .u1 ((g.2 .u1).mpr rfl)
          cases e
  · intro h
    cases h.2 with
    | intro u hu =>
      have e := mc_gm u hu.1
      rw [e] at hu
      exact hu.2.2.1 _ hG2

-- Tabla de mutantes muertos (todas las premisas, una a una).
theorem mutant_kill_table :
    (¬ MU_self.AxA3 ∧ ¬ Target35 MU_self .w0 (STall MU_self)) ∧
    (¬ STPrem M3 .w0 ST_m3 .u ∧ ¬ Target35 M3 .w0 ST_m3) ∧
    (¬ WeakPSR_Diag MU0 .w0 ∧ ¬ Target35 MU0 .w0 (STall MU0)) ∧
    (¬ GroundInheritance MI .w0 ∧ ¬ Target35 MI .w0 (fun _ x => x = .a)) ∧
    (¬ UncausedClause MC .w0 (fun _ _ => False) ∧ ¬ Target35 MC .w0 (fun _ x => x = .a)) :=
  ⟨⟨(mutant_noA3 (fun _ _ => False)).1, (mutant_noA3 (fun _ _ => False)).2.2.2.2.2⟩,
   ⟨(mutant_noST (fun _ _ => False)).2.1, (mutant_noST (fun _ _ => False)).2.2.2.2.2⟩,
   ⟨(mutant_noDiag (fun _ _ => False)).2.2.1, (mutant_noDiag (fun _ _ => False)).2.2.2.2.2⟩,
   ⟨(mutant_noInheritance (fun _ _ => False)).2.2.2.1,
     (mutant_noInheritance (fun _ _ => False)).2.2.2.2.2⟩,
   ⟨(mutant_noUncaused (fun _ _ => False)).2.2.2.2.1,
     (mutant_noUncaused (fun _ _ => False)).2.2.2.2.2⟩⟩

-- ============================================================
-- 49. TABLA `#print axioms` v3–v3.5 (Lean 4.36.0, teoremas de §14–§48)
-- ============================================================
--   e_dne_c0                                 CONSTRUCTIVO (0 axiomas)
--   e_dne_not_c1                             CONSTRUCTIVO (0 axiomas)
--   e_dne_g0                                 CONSTRUCTIVO (0 axiomas)
--   e_dne_g1                                 CONSTRUCTIVO (0 axiomas)
--   m_dne_core                               CONSTRUCTIVO (0 axiomas)
--   nec_existence_iff_dne                    CONSTRUCTIVO (0 axiomas)
--   theorem1b_iff_dne                        CONSTRUCTIVO (0 axiomas)
--   necGrounding_implies_dn                  CONSTRUCTIVO (0 axiomas)
--   theorem2a_constructive                   CONSTRUCTIVO (0 axiomas)
--   cantor_no_reification                    CONSTRUCTIVO (0 axiomas)
--   fine_fact_grounding_inconsistent         CONSTRUCTIVO (0 axiomas)
--   core_plus_reify_inconsistent             CONSTRUCTIVO (0 axiomas)
--   core_models_of_every_size                CONSTRUCTIVO (0 axiomas)
--   mem_le_listSum                           CONSTRUCTIVO (0 axiomas)
--   fin_psr_not_enough                       propext (no clásico)
--   wf_path_constructive                     CONSTRUCTIVO (0 axiomas)
--   wf_path_classical                        CLÁSICO: propext, Classical.choice, Quot.sound
--   wf_path_without_A2                       CONSTRUCTIVO (0 axiomas)
--   m_humeU_core                             propext (no clásico)
--   core_not_wellfounded                     propext (no clásico)
--   m_pruss_A3                               CONSTRUCTIVO (0 axiomas)
--   pruss_S5_countermodel                    CONSTRUCTIVO (0 axiomas)
--   weakA2_transfer_gives_A2                 CONSTRUCTIVO (0 axiomas)
--   genSub_cont_iff                          CONSTRUCTIVO (0 axiomas)
--   genSub_core_iff                          CONSTRUCTIVO (0 axiomas)
--   genSub_preserves_core                    CONSTRUCTIVO (0 axiomas)
--   prod_core                                CLÁSICO: propext, Classical.choice, Quot.sound
--   m3_sq_core                               CLÁSICO: propext, Classical.choice, Quot.sound
--   m_poly_not_product                       CONSTRUCTIVO (0 axiomas)
--   allMasks_complete                        propext, Quot.sound (no clásico)
--   FinModel.chk_iff_core                    CLÁSICO: propext, Classical.choice, Quot.sound
--   FinModel.check_correct                   CLÁSICO: propext, Classical.choice, Quot.sound
--   FinModel.chk_sound                       CLÁSICO: propext, Classical.choice, Quot.sound
--   FinModel.chk_complete                    propext, Quot.sound (no clásico)
--   FinModel.check_sound                     CLÁSICO: propext, Classical.choice, Quot.sound
--   FinModel.check_complete                  propext, Quot.sound (no clásico)
--   FinModel.checkTrans_correct              propext (no clásico)
--   FinModel.checkUniv_correct               propext (no clásico)
--   FinModel.checkNec_correct                propext, Quot.sound (no clásico)
--   FinModel.chkAsym_iff                     propext (no clásico)
--   FinModel.checkAsym_correct               propext (no clásico)
--   F3_accepted                              propext, Quot.sound (no clásico)
--   F3_noA1_rejected                         propext, Quot.sound (no clásico)
--   F3_noA2_rejected                         propext, Quot.sound (no clásico)
--   F3_noA3_rejected                         propext, Quot.sound (no clásico)
--   F3_layers                                propext, Quot.sound (no clásico)
--   F3_all_checked                           CLÁSICO: propext, Classical.choice, Quot.sound
--   F3_core                                  CLÁSICO: propext, Classical.choice, Quot.sound
--   F3_noA1_not_core                         propext, Quot.sound (no clásico)
--   F3_noA2_not_core                         propext, Quot.sound (no clásico)
--   F3_noA3_not_core                         propext, Quot.sound (no clásico)
--   m_wf2_inducedSG                          CONSTRUCTIVO (0 axiomas)
--   wf_path_without_A2_own                   propext (no clásico)
--   weakA2World_local_constructive           CONSTRUCTIVO (0 axiomas)
--   weakA2World_S5_constructive              CONSTRUCTIVO (0 axiomas)
--   weakA2World_S5                           CLÁSICO: propext, Classical.choice, Quot.sound
--   weakA2World_S4_countermodel              propext (no clásico)
--   ground_not_ST                            CONSTRUCTIVO (0 axiomas)
--   indep_ST                                 CONSTRUCTIVO (0 axiomas)
--   A2_iff_sing_agg                          CONSTRUCTIVO (0 axiomas)
--   not_A2_forces                            CONSTRUCTIVO (0 axiomas)
--   hume_keeps_sing_drops_agg                propext (no clásico)
--   finhume_keeps_finite_agg                 propext (no clásico)
--   pruss_weak_to_strong                     CONSTRUCTIVO (0 axiomas)
--   pruss_weak_to_strong_classical           CLÁSICO: propext, Classical.choice, Quot.sound
--   pruss_self_refutation                    CONSTRUCTIVO (0 axiomas)
--   pruss_premises_consistent                CONSTRUCTIVO (0 axiomas)
--   pruss_needs_distribution                 CLÁSICO: propext, Classical.choice, Quot.sound
--   explG_factive                            CONSTRUCTIVO (0 axiomas)
--   explG_mono                               CONSTRUCTIVO (0 axiomas)
--   explG_dist                               CONSTRUCTIVO (0 axiomas)
--   exprop_contingent                        CONSTRUCTIVO (0 axiomas)
--   A2_to_strongPSR_Ex                       CONSTRUCTIVO (0 axiomas)
--   strongPSR_Ex_to_A2                       CONSTRUCTIVO (0 axiomas)
--   A2_iff_strongPSR_Ex                      CONSTRUCTIVO (0 axiomas)
--   inheritance_needed                       CONSTRUCTIVO (0 axiomas)
--   pruss_to_A2_dn                           CONSTRUCTIVO (0 axiomas)
--   pruss_to_A2                              CLÁSICO: propext, Classical.choice, Quot.sound
--   pruss_to_necessary_ground                CLÁSICO: propext, Classical.choice, Quot.sound
--   m_pruss_noG1                             CONSTRUCTIVO (0 axiomas)
--   m_pruss_expl2                            CONSTRUCTIVO (0 axiomas)
--   restricted_weakPSR_escape                CONSTRUCTIVO (0 axiomas)
--   m_pruss_unrestricted_weakPSR_fails       CONSTRUCTIVO (0 axiomas)
--   exprop_not_reification                   CONSTRUCTIVO (0 axiomas)
--   inheritance_gives_bridge                 CONSTRUCTIVO (0 axiomas)
--   explG_groundToExpl                       CONSTRUCTIVO (0 axiomas)
--   pruss_bridge_derives_A2_dn               CONSTRUCTIVO (0 axiomas)
--   pruss_bridge_derives_A2                  CLÁSICO: propext, Classical.choice, Quot.sound
--   pruss_bridge_chain                       CLÁSICO: propext, Classical.choice, Quot.sound
--   pruss_collapse_at_w0                     CONSTRUCTIVO (0 axiomas)
--   global_nontriviality_impossible          CONSTRUCTIVO (0 axiomas)
--   exprop_u_everywhere                      CONSTRUCTIVO (0 axiomas)
--   nontrivial_pruss_model                   CONSTRUCTIVO (0 axiomas)
--   pruss_fails_if_restricted_to_ExProp      CONSTRUCTIVO (0 axiomas)
--   uncaused_routeA                          CLÁSICO: propext, Classical.choice, Quot.sound
--   acc_min_nec                              CLÁSICO: propext, Classical.choice, Quot.sound
--   uncaused_routeB                          CLÁSICO: propext, Classical.choice, Quot.sound
--   necEx_not_cont                           CONSTRUCTIVO (0 axiomas)
--   uncaused_master_A                        CLÁSICO: propext, Classical.choice, Quot.sound
--   uncaused_master_B                        CLÁSICO: propext, Classical.choice, Quot.sound
--   m3_inducedSG_wf                          CONSTRUCTIVO (0 axiomas)
--   uncaused_premises_consistent             CONSTRUCTIVO (0 axiomas)
--   fin_cover_necessary_ground               CONSTRUCTIVO (0 axiomas)
--   fin_cover_necessary_ground_classical     CLÁSICO: propext, Classical.choice, Quot.sound
--   st_implies_cont_derived                  CONSTRUCTIVO (0 axiomas)
--   ground_not_ST_derived                    CONSTRUCTIVO (0 axiomas)
--   indep_st_manifold                        CONSTRUCTIVO (0 axiomas)
--   grim_reaper_inconsistent                 CONSTRUCTIVO (0 axiomas)
--   grim_reaper_finite_consistent            CONSTRUCTIVO (0 axiomas)
--   patchwork_no_infinite_past               CONSTRUCTIVO (0 axiomas)
--   infinite_past_without_patchwork          CONSTRUCTIVO (0 axiomas)
--   causal_no_descending_chain               CONSTRUCTIVO (0 axiomas)
--   not_acc_step                             CLÁSICO: propext, Classical.choice, Quot.sound
--   accChain_desc                            CLÁSICO: propext, Classical.choice, Quot.sound
--   wf_of_no_desc_chain                      CLÁSICO: propext, Classical.choice, Quot.sound
--   causal_finitism                          CLÁSICO: propext, Classical.choice, Quot.sound
--   causal_patchwork_needed                  CONSTRUCTIVO (0 axiomas)
--   wf_sub                                   CONSTRUCTIVO (0 axiomas)
--   uncaused_from_causal_finitism            CLÁSICO: propext, Classical.choice, Quot.sound
--   descriptions_count                       propext, Quot.sound (no clásico)
--   allStrings_length                        propext, Quot.sound (no clásico)
--   cnt_false                                propext (no clásico)
--   cnt_or                                   propext, Quot.sound (no clásico)
--   cnt_eq                                   propext, Quot.sound (no clásico)
--   kolmogorov_counting                      propext, Quot.sound (no clásico)
--   compressible_lt                          propext, Quot.sound (no clásico)
--   compressible_fraction                    propext, Quot.sound (no clásico)
--   brute_lawlike_credence_small             propext, Quot.sound (no clásico)
--   composite_contingent                     CONSTRUCTIVO (0 axiomas)
--   located_contingent                       CONSTRUCTIVO (0 axiomas)
--   spacetime_by_parts                       CONSTRUCTIVO (0 axiomas)
--   mb_cont_ab                               propext (no clásico)
--   indep_rigid_block                        propext (no clásico)
--   encierro_master                          CLÁSICO: propext, Classical.choice, Quot.sound
--   encierro_disjunctive                     CLÁSICO: propext, Classical.choice, Quot.sound
--   explAt_props                             CONSTRUCTIVO (0 axiomas)
--   stnone_ok                                CONSTRUCTIVO (0 axiomas)
--   mu_A1                                    propext (no clásico)
--   mu_noNec                                 propext (no clásico)
--   w3_ne10                                  CONSTRUCTIVO (0 axiomas)
--   w3_ne01                                  CONSTRUCTIVO (0 axiomas)
--   mu_noBrute                               propext (no clásico)
--   mu_notTarget                             propext (no clásico)
--   mu0_base                                 propext (no clásico)
--   cm_noA1                                  CONSTRUCTIVO (0 axiomas)
--   cm_noA3                                  propext (no clásico)
--   cm_noFact                                propext (no clásico)
--   cm_noDist                                CLÁSICO: propext, Classical.choice, Quot.sound
--   cm_noWeak                                propext (no clásico)
--   cm_noBridge                              propext (no clásico)
--   cm_noST                                  CONSTRUCTIVO (0 axiomas)
--   m3c_nec_u                                CONSTRUCTIVO (0 axiomas)
--   cm_noNoCGN                               CONSTRUCTIVO (0 axiomas)
--   mc_cont                                  propext (no clásico)
--   mc_nec                                   propext (no clásico)
--   mc_step                                  propext (no clásico)
--   cm_noBruteCF                             propext (no clásico)
--   contrastive_trilemma_dn                  CONSTRUCTIVO (0 axiomas)
--   contrastive_trilemma                     CLÁSICO: propext, Classical.choice, Quot.sound
--   contrastive_pairs_consistent             propext (no clásico)
--   fine_implies_patchwork                   CONSTRUCTIVO (0 axiomas)
--   fine_patchwork_no_infinite_past          CONSTRUCTIVO (0 axiomas)
--   mechF_eq                                 propext (no clásico)
--   mechF_ne                                 propext (no clásico)
--   fn_lawful_nat                            propext (no clásico)
--   fn_lawful                                propext (no clásico)
--   recombination_countermodel               propext (no clásico)
--   recombination_denial_cost                CONSTRUCTIVO (0 axiomas)
--   unity_gives_cfweak                       CONSTRUCTIVO (0 axiomas)
--   cf_gives_cfweak                          CONSTRUCTIVO (0 axiomas)
--   acc_min_pred                             CLÁSICO: propext, Classical.choice, Quot.sound
--   gm_nec                                   CLÁSICO: propext, Classical.choice, Quot.sound
--   gm_step                                  CONSTRUCTIVO (0 axiomas)
--   routeB_strong                            CLÁSICO: propext, Classical.choice, Quot.sound
--   gm_cause_step                            CLÁSICO: propext, Classical.choice, Quot.sound
--   uncaused_denial_cost                     CLÁSICO: propext, Classical.choice, Quot.sound
--   wf_no_chain                              CONSTRUCTIVO (0 axiomas)
--   md_cont                                  propext (no clásico)
--   md_cont_a                                propext (no clásico)
--   md_core                                  propext (no clásico)
--   md_wf                                    propext (no clásico)
--   md_gm                                    propext (no clásico)
--   routeB_gap_needed                        propext (no clásico)
--   fitch_unexplainable                      CONSTRUCTIVO (0 axiomas)
--   diag_iff_strong_dn                       CONSTRUCTIVO (0 axiomas)
--   diag_PSR_to_A2_dn                        CONSTRUCTIVO (0 axiomas)
--   diag_PSR_to_A2                           CLÁSICO: propext, Classical.choice, Quot.sound
--   diag_of_A2                               CONSTRUCTIVO (0 axiomas)
--   inheritance_of_A2                        CONSTRUCTIVO (0 axiomas)
--   fitch_price                              CLÁSICO: propext, Classical.choice, Quot.sound
--   relevance_from_hume                      CLÁSICO: propext, Classical.choice, Quot.sound
--   inheritance_from_truthmaking             CONSTRUCTIVO (0 axiomas)
--   bridge_from_hume                         CLÁSICO: propext, Classical.choice, Quot.sound
--   inheritance_denial_cost                  CLÁSICO: propext, Classical.choice, Quot.sound
--   m3_humean_recomb                         CONSTRUCTIVO (0 axiomas)
--   noCGN_of_GDG                             CONSTRUCTIVO (0 axiomas)
--   noCGN_denial_cost                        CLÁSICO: propext, Classical.choice, Quot.sound
--   encierro_v35                             CLÁSICO: propext, Classical.choice, Quot.sound
--   encierro_v35_disjunctive                 CLÁSICO: propext, Classical.choice, Quot.sound
--   a3_denial_cost                           CONSTRUCTIVO (0 axiomas)
--   st_denial_cost                           CONSTRUCTIVO (0 axiomas)
--   mu_notTarget35                           propext (no clásico)
--   mu_stprem                                propext (no clásico)
--   mutant_noA3                              propext (no clásico)
--   mutant_noST                              CONSTRUCTIVO (0 axiomas)
--   mutant_noDiag                            propext (no clásico)
--   mi_noNec                                 propext (no clásico)
--   mi_ab_w0                                 propext (no clásico)
--   mutant_noInheritance                     propext (no clásico)
--   mc_core                                  propext (no clásico)
--   mc_cont_a                                propext (no clásico)
--   mc_gm                                    propext (no clásico)
--   mutant_noUncaused                        propext (no clásico)
--   mutant_kill_table                        propext (no clásico)

-- ############################################################
-- v3.6 — OBJECIONES PUBLICADAS Y DISCRIMINACIÓN TEÍSMO/NATURALISMO
-- ############################################################

-- ============================================================
-- 50. RUTA C: Corte + unicidad de miembros del fundamento (minimiza NoBrute)
-- ============================================================
def UniqueGM (M : Model) (w0 : M.W) : Prop :=
  ∀ x y, GM M w0 x → GM M w0 y → x = y

-- Sin buena fundación, sin NoBrute, sin GDG: Corte + UniqueGM bastan.
theorem routeC (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (hCut : Cut M w0)
    (hU : UniqueGM M w0) :
    ∃ u, GM M w0 u ∧ M.NecEx w0 u ∧ ∀ Z, ¬ M.G w0 Z (fun y => y = u) := by
  cases Model.theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    cases hX.2.1 with
    | intro x hx =>
      have hgx : GM M w0 x := ⟨X, hX.1, hx⟩
      refine ⟨x, hgx, gm_nec M w0 ax x hgx, fun Z hZ => ?_⟩
      have h3 := ax.A3 w0 Z _ hZ
      cases h3.1 with
      | intro z hz =>
        exact h3.2.2.2 z hz (hU z x (gm_step M w0 ax hCut x hgx Z hZ z hz) hgx)

-- NoBrute + NoCGN (núcleo) ⇒ UniqueGM: la ruta C generaliza la parte de
-- unicidad de la ruta A.
theorem uniqueGM_of_noBrute (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hN : M.NoContingentGroundsNecessary w0) (hNB : M.NoBruteNecessaryMultiplicity w0) :
    UniqueGM M w0 := by
  cases Model.layer_derived_global_uniqueness M w0 ax hN hNB with
  | intro u hu =>
    intro x y hx hy
    cases hx with
    | intro X hX =>
      cases hy with
      | intro Y hY => exact ((hu.2.2 X hX.1 x).mp hX.2).trans ((hu.2.2 Y hY.1 y).mp hY.2).symm

-- Corte SOLO no basta: MC2 (u1, u2 fundamentan cada uno Cont y se fundamentan
-- mutuamente). Núcleo y Corte valen; UniqueGM y CFweak fallan; ningún
-- miembro de un fundamento es no causado.
def MC2 : Model where
  W := W2
  R := fun _ _ => True
  D := DC
  E := EC
  G := fun w X Y => w = .w0 ∧
    (((∀ x, X x ↔ x = .u1) ∧ (∀ y, Y y ↔ y = .a)) ∨
     ((∀ x, X x ↔ x = .u2) ∧ (∀ y, Y y ↔ y = .a)) ∨
     ((∀ x, X x ↔ x = .u2) ∧ (∀ y, Y y ↔ y = .u1)) ∨
     ((∀ x, X x ↔ x = .u1) ∧ (∀ y, Y y ↔ y = .u2)))

theorem mc2_cont_iff (y : DC) : MC2.Cont .w0 y ↔ y = .a := by
  constructor
  · intro h
    cases y with
    | a => rfl
    | u1 => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial
    | u2 => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial
  · intro e
    rw [e]
    exact ⟨trivial, .w1, trivial, fun h => h⟩

theorem mc2_core : MC2.CoreAxioms .w0 := by
  refine ⟨⟨.a, (mc2_cont_iff .a).mpr rfl⟩, ?_, ?_⟩
  · intro Y hNE hAll
    refine ⟨fun x => x = .u1, rfl, Or.inl ⟨fun _ => Iff.rfl, fun y => ⟨fun hy => (mc2_cont_iff y).mp (hAll y hy), fun hy => ?_⟩⟩⟩
    rw [hy]
    cases hNE with
    | intro y0 h0 =>
      have e := (mc2_cont_iff y0).mp (hAll y0 h0)
      rw [e] at h0
      exact h0
  · intro w X Y hG
    cases hG with
    | intro hw h =>
      cases hw
      have hJ : ∀ Z : DC → Prop, MC2.JointEx .w0 Z := fun _ x _ => by cases x <;> exact trivial
      have disj : ∀ (c d : DC), c ≠ d → (∀ x, X x ↔ x = c) → (∀ y, Y y ↔ y = d) →
          (∃ x, X x) ∧ MC2.JointEx .w0 X ∧ MC2.JointEx .w0 Y ∧ MC2.Disjoint X Y :=
        fun c d hcd hX hY => ⟨⟨c, (hX c).mpr rfl⟩, hJ X, hJ Y, fun x hx hy =>
          hcd (((hX x).mp hx).symm.trans ((hY x).mp hy))⟩
      cases h with
      | inl h => exact disj .u1 .a (fun e => by cases e) h.1 h.2
      | inr h =>
        cases h with
        | inl h => exact disj .u2 .a (fun e => by cases e) h.1 h.2
        | inr h =>
          cases h with
          | inl h => exact disj .u2 .u1 (fun e => by cases e) h.1 h.2
          | inr h => exact disj .u1 .u2 (fun e => by cases e) h.1 h.2

theorem mc2_G_cont (c : DC) (hc : c = .u1 ∨ c = .u2) :
    MC2.G .w0 (fun x => x = c) (MC2.Cont .w0) := by
  cases hc with
  | inl e => rw [e]; exact ⟨rfl, Or.inl ⟨fun _ => Iff.rfl, mc2_cont_iff⟩⟩
  | inr e => rw [e]; exact ⟨rfl, Or.inr (Or.inl ⟨fun _ => Iff.rfl, mc2_cont_iff⟩)⟩

theorem mc2_G_cont_ext (X : DC → Prop) (c : DC) (hc : c = .u1 ∨ c = .u2)
    (hX : ∀ x, X x ↔ x = c) : MC2.G .w0 X (MC2.Cont .w0) := by
  cases hc with
  | inl e => rw [e] at hX; exact ⟨rfl, Or.inl ⟨hX, mc2_cont_iff⟩⟩
  | inr e => rw [e] at hX; exact ⟨rfl, Or.inr (Or.inl ⟨hX, mc2_cont_iff⟩)⟩

-- Clasificación de los fundamentos de Cont en MC2.
theorem mc2_ground_cont (X : DC → Prop) (h : MC2.G .w0 X (MC2.Cont .w0)) :
    (∀ x, X x ↔ x = .u1) ∨ (∀ x, X x ↔ x = .u2) := by
  have ha : MC2.Cont .w0 .a := (mc2_cont_iff .a).mpr rfl
  cases h.2 with
  | inl g => exact Or.inl g.1
  | inr g =>
    cases g with
    | inl g => exact Or.inr g.1
    | inr g =>
      cases g with
      | inl g => have e := (g.2 .a).mp ha; cases e
      | inr g => have e := (g.2 .a).mp ha; cases e

-- Clasificación de los fundamentos de un singular {x}.
theorem mc2_ground_single (Z : DC → Prop) (x : DC) (h : MC2.G .w0 Z (fun y => y = x)) :
    (x = .a ∧ ((∀ z, Z z ↔ z = .u1) ∨ (∀ z, Z z ↔ z = .u2))) ∨
    (x = .u1 ∧ ∀ z, Z z ↔ z = .u2) ∨ (x = .u2 ∧ ∀ z, Z z ↔ z = .u1) := by
  cases h.2 with
  | inl g => exact Or.inl ⟨(g.2 x).mp rfl, Or.inl g.1⟩
  | inr g =>
    cases g with
    | inl g => exact Or.inl ⟨(g.2 x).mp rfl, Or.inr g.1⟩
    | inr g =>
      cases g with
      | inl g => exact Or.inr (Or.inl ⟨(g.2 x).mp rfl, g.1⟩)
      | inr g => exact Or.inr (Or.inr ⟨(g.2 x).mp rfl, g.1⟩)

theorem mc2_cut : Cut MC2 .w0 := by
  intro X Z x hX hx hZ
  have hxc : x = .u1 ∨ x = .u2 := by
    cases mc2_ground_cont X hX with
    | inl h => exact Or.inl ((h x).mp hx)
    | inr h => exact Or.inr ((h x).mp hx)
  cases mc2_ground_single Z x hZ with
  | inl h =>
    exfalso
    rw [h.1] at hxc
    cases hxc with
    | inl e => cases e
    | inr e => cases e
  | inr h =>
    cases h with
    | inl h =>
      -- x = u1, Z = {u2}; X = {u1}
      apply mc2_G_cont_ext _ .u2 (Or.inr rfl)
      intro y
      constructor
      · intro hy
        cases hy with
        | inl hy =>
          exfalso
          cases mc2_ground_cont X hX with
          | inl hX1 => exact hy.2 (((hX1 y).mp hy.1).trans h.1.symm)
          | inr hX2 =>
            have e := (hX2 x).mp hx
            rw [h.1] at e
            cases e
        | inr hy => exact (h.2 y).mp hy
      · intro e
        exact Or.inr ((h.2 y).mpr e)
    | inr h =>
      apply mc2_G_cont_ext _ .u1 (Or.inl rfl)
      intro y
      constructor
      · intro hy
        cases hy with
        | inl hy =>
          exfalso
          cases mc2_ground_cont X hX with
          | inl hX1 =>
            have e := (hX1 x).mp hx
            rw [h.1] at e
            cases e
          | inr hX2 => exact hy.2 (((hX2 y).mp hy.1).trans h.1.symm)
        | inr hy => exact (h.2 y).mp hy
      · intro e
        exact Or.inr ((h.2 y).mpr e)

theorem mc2_gm (c : DC) (hc : c = .u1 ∨ c = .u2) : GM MC2 .w0 c :=
  ⟨fun x => x = c, mc2_G_cont c hc, rfl⟩

theorem chainC_u (n : Nat) : chainC n = .u1 ∨ chainC n = .u2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    show nextC (chainC n) = .u1 ∨ nextC (chainC n) = .u2
    cases ih with
    | inl h => rw [h]; exact Or.inr rfl
    | inr h => rw [h]; exact Or.inl rfl

theorem mc2_step (x : DC) (hx : x = .u1 ∨ x = .u2) : inducedSG MC2 .w0 (nextC x) x := by
  cases hx with
  | inl e => rw [e]; exact ⟨fun z => z = .u2, fun z => z = .u1,
      ⟨rfl, Or.inr (Or.inr (Or.inl ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩))⟩, rfl, rfl⟩
  | inr e => rw [e]; exact ⟨fun z => z = .u1, fun z => z = .u2,
      ⟨rfl, Or.inr (Or.inr (Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩))⟩, rfl, rfl⟩

theorem cut_alone_insufficient :
    MC2.CoreAxioms .w0 ∧ Cut MC2 .w0 ∧ ¬ UniqueGM MC2 .w0 ∧
    (∀ r, ¬ CFweak MC2 .w0 r) ∧
    ¬ ∃ u, GM MC2 .w0 u ∧ ∀ Z, ¬ MC2.G .w0 Z (fun y => y = u) := by
  refine ⟨mc2_core, mc2_cut, fun h => ?_, fun r hCF => ?_, ?_⟩
  · have e := h .u1 .u2 (mc2_gm .u1 (Or.inl rfl)) (mc2_gm .u2 (Or.inr rfl))
    cases e
  · exact grim_reaper_inconsistent (hCF.1 ⟨chainC, fun n =>
      hCF.2 _ _ (mc2_step (chainC n) (chainC_u n)) (mc2_gm _ (chainC_u n))⟩)
  · intro h
    cases h with
    | intro u hu =>
      have hc : u = .u1 ∨ u = .u2 := by
        cases hu.1 with
        | intro X hX =>
          cases mc2_ground_cont X hX.1 with
          | inl h => exact Or.inl ((h u).mp hX.2)
          | inr h => exact Or.inr ((h u).mp hX.2)
      cases hc with
      | inl e =>
        rw [e] at hu
        exact hu.2 (fun z => z = .u2)
          ⟨rfl, Or.inr (Or.inr (Or.inl ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩))⟩
      | inr e =>
        rw [e] at hu
        exact hu.2 (fun z => z = .u1)
          ⟨rfl, Or.inr (Or.inr (Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩))⟩

-- ============================================================
-- 51. OPPY: estado inicial necesario NATURAL (modelo compilado)
-- ============================================================
-- M3 leído como Oppy: u = estado inicial (singularidad) necesario y
-- espaciotemporal. Valen A3, PSR diagonal, herencia y la cláusula del no
-- causado; existe un necesario no causado miembro del fundamento — pero es
-- ESPACIOTEMPORAL. El ÚNICO precio que paga Oppy en encierro_v35 es STPrem.
theorem m3_G_cont : M3.G .w0 (fun x => x = .u) (M3.Cont .w0) := by
  cases m3_core.A2 (M3.Cont .w0) ⟨.a, trivial, .w2, trivial, fun h => h⟩ (fun _ h => h) with
  | intro X hX =>
    exact ⟨fun _ => Iff.rfl, hX.2.1, hX.2.2⟩

theorem oppy_model (r : D3 → D3 → Prop) :
    M3.AxA3 ∧ WeakPSR_Diag M3 .w0 ∧ GroundInheritance M3 .w0 ∧ UncausedClause M3 .w0 r ∧
    ¬ STPrem M3 .w0 ST_m3 .u ∧
    (∃ s, GM M3 .w0 s ∧ M3.NecEx .w0 s ∧ (∀ Z, ¬ M3.G .w0 Z (fun y => y = s)) ∧ ST_m3 .w0 s) ∧
    ¬ M3.NecessitatingGrounding .w0 := by
  have hm := mutant_noST r
  refine ⟨hm.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.1,
    ⟨.u, ⟨_, m3_G_cont, rfl⟩, ⟨trivial, fun v _ => by cases v <;> exact trivial⟩,
      fun Z hZ => (hZ.2.2 .u rfl).2 rfl, rfl⟩,
    Model.theorem2a_no_necessitating_grounding M3 .w0 m3_core⟩

-- Para TODO modelo del núcleo (teísta u Oppy): el fundamento necesario no
-- puede necesitar lo contingente; ejerce un poder indeterminista
-- (theorem2a/2c). Un estado inicial DETERMINISTA y necesario es inconsistente
-- con el núcleo: Oppy debe aceptar un estado inicial con azar objetivo.
theorem oppy_must_be_indeterministic (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ¬ M.NecessitatingGrounding w0 ∧
    ∃ X, M.IndeterministicPower w0 X (M.Cont w0) ∧ (∀ u, X u → M.NecEx w0 u) :=
  ⟨Model.theorem2a_no_necessitating_grounding M w0 ax,
    Model.theorem2c_indeterministic_power M w0 ax⟩

-- ============================================================
-- 52. DISCRIMINACIÓN TEÍSMO / NATURALISMO
-- ============================================================
-- Perfil del fundamento bajo encierro_v35 (rama GDG + NoBrute):
-- único necesario, único fundamento de toda la contingencia, no causado,
-- no espaciotemporal, no necesitante y con poder indeterminista.
theorem ground_profile (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hA3 : M.AxA3) (hST : STPrem M w0 ST st) (hD : WeakPSR_Diag M w0)
    (hInh : GroundInheritance M w0) (hG : GDG M w0) (hNB : M.NoBruteNecessaryMultiplicity w0) :
    ∃ u, M.NecEx w0 u ∧ (∀ v, M.NecEx w0 v → v = u) ∧
      (∀ X, M.G w0 X (M.Cont w0) → ∀ x, X x ↔ x = u) ∧
      (∀ Z, ¬ M.G w0 Z (fun y => y = u)) ∧ ¬ ST w0 u ∧
      ¬ M.NecessitatingGrounding w0 ∧
      (∃ X, M.IndeterministicPower w0 X (M.Cont w0) ∧ X u) := by
  have ax : M.CoreAxioms w0 := ⟨⟨st, hST.2⟩, diag_PSR_to_A2 M w0 hInh hD, hA3⟩
  have hSC := st_implies_cont_derived M w0 ST st hST.1 hST.2
  cases uncaused_routeA M w0 ax (noCGN_of_GDG M w0 hA3 hG) hNB with
  | intro u hu =>
    cases Model.theorem2c_indeterministic_power M w0 ax with
    | intro X hX =>
      cases (ax.A3 w0 X _ hX.1.1).1 with
      | intro x hx =>
        have hxu : x = u := (hu.2.2.1 X hX.1.1 x).mp hx
        rw [hxu] at hx
        exact ⟨u, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2,
          fun hs => necEx_not_cont M w0 u hu.1 (hSC u hs),
          Model.theorem2a_no_necessitating_grounding M w0 ax, X, hX.1, hx⟩

-- Lo que distingue al teísta de Oppy es EXACTAMENTE la premisa ST: con todas
-- las demás premisas, ambas lecturas son consistentes (oppy_model vs
-- ground_profile). Agencia/personalidad NO se deriva: el "poder
-- indeterminista" es compartido por el estado inicial con azar de Oppy.

-- ============================================================
-- 53. VAN INWAGEN (colapso modal): la salida de F*+
-- ============================================================
-- La "gran conjunción contingente" se modela como ExProp(Cont w0). Está
-- explicada (ExplG) en w0, su fundamento X es EXTERNO (disjunto: no hay
-- autoexplicación, cuerno 2 de van Inwagen) y NO la necesita (hay un mundo
-- accesible con X y sin ella: cuerno 1 evitado). Precio: explicación no
-- necesitante, i.e. sin explicación contrastiva (ver §40, tu quoque §36).
theorem vanInwagen_escape (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ExplG M w0 (ExProp M (M.Cont w0)) ∧
    ∃ X, M.G w0 X (M.Cont w0) ∧ M.Disjoint X (M.Cont w0) ∧ (∀ x, X x → M.NecEx w0 x) ∧
      ∃ v, M.R w0 v ∧ M.JointEx v X ∧ ¬ ExProp M (M.Cont w0) v := by
  cases Model.theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    have hJC := Model.lemma1_joint_contingency M w0 (M.Cont w0) ax.A1 (fun _ h => h)
    refine ⟨⟨X, M.Cont w0, hX.1, hJC.1, fun _ h => h⟩, X, hX.1, hX.2.2.2, hX.2.2.1, ?_⟩
    cases hJC.2 with
    | intro v hv => exact ⟨v, hv.1, fun u hu => (hX.2.2.1 u hu).2 v hv.1, hv.2⟩

-- ============================================================
-- 54. TABLA `#print axioms` v3.6 (Lean 4.36.0, teoremas de §50–§53)
-- ============================================================
--   routeC                                   CLÁSICO (propext, Classical.choice, Quot.sound)
--   uniqueGM_of_noBrute                      CLÁSICO (propext, Classical.choice, Quot.sound)
--   mc2_cont_iff                             propext (no clásico)
--   mc2_core                                 propext (no clásico)
--   mc2_G_cont                               propext (no clásico)
--   mc2_G_cont_ext                           propext (no clásico)
--   mc2_ground_cont                          propext (no clásico)
--   mc2_ground_single                        propext (no clásico)
--   mc2_cut                                  propext (no clásico)
--   mc2_gm                                   propext (no clásico)
--   chainC_u                                 propext (no clásico)
--   mc2_step                                 propext (no clásico)
--   cut_alone_insufficient                   propext (no clásico)
--   m3_G_cont                                CONSTRUCTIVO (0 axiomas)
--   oppy_model                               CLÁSICO (propext, Classical.choice, Quot.sound)
--   oppy_must_be_indeterministic             CLÁSICO (propext, Classical.choice, Quot.sound)
--   ground_profile                           CLÁSICO (propext, Classical.choice, Quot.sound)
--   vanInwagen_escape                        CLÁSICO (propext, Classical.choice, Quot.sound)
-- Ningún axioma propio; ningún sorry. Las filas CLÁSICO heredan de theorem1b/2a.

-- ############################################################
-- v3.7 — FLANQUEO: STPrem desde premisas naturalistas, Dana–Schmid,
-- Della Rocca, p-morfismos, brecha de agencia, encierro final.
-- ############################################################

-- ============================================================
-- 55. STPrem DESDE PREMISAS QUE EL NATURALISTA ACEPTA
-- ============================================================
-- s = variedad espaciotemporal / estado inicial. Cuatro principios
-- naturalistas, de más fuerte a más débil:
--  (N1) composición rígida por partes contingentes;
--  (N2) acoplamiento dinámico (métrica acoplada a materia contingente);
--  (N3) s fija algún hecho físico contingente (constantes, condiciones
--       iniciales, chances);
--  (N4) dictum de Hume en s: s puede faltar mientras queda cualquier otra cosa.
def ComposedOfContingent (M : Model) (w0 : M.W) (s : M.D) : Prop :=
  ∃ p, M.Part p s ∧ M.Cont w0 p ∧ ∀ v, M.R w0 v → M.E v s → M.E v p
def CoupledToContingent (M : Model) (w0 : M.W) (s : M.D) : Prop :=
  ∃ y, M.Cont w0 y ∧ ∀ v, M.R w0 v → M.E v s → M.E v y
def FixesContingent (M : Model) (w0 : M.W) (s : M.D) : Prop :=
  ∃ q : M.W → Prop, q w0 ∧ (∃ v, M.R w0 v ∧ ¬ q v) ∧ ∀ v, M.R w0 v → M.E v s → q v
def HumeDictumAt (M : Model) (w0 : M.W) (s : M.D) : Prop :=
  ∀ y, y ≠ s → M.E w0 y → ∃ v, M.R w0 v ∧ M.E v y ∧ ¬ M.E v s

theorem composed_coupled (M : Model) (w0 : M.W) (s : M.D) :
    ComposedOfContingent M w0 s → CoupledToContingent M w0 s
  | ⟨p, _, hc, hd⟩ => ⟨p, hc, hd⟩

theorem coupled_fixes (M : Model) (w0 : M.W) (s : M.D) :
    CoupledToContingent M w0 s → FixesContingent M w0 s
  | ⟨y, hc, hd⟩ => ⟨fun v => M.E v y, hc.1, hc.2, hd⟩

-- N3 es EXACTAMENTE la contingencia de s (0 axiomas): no hay principio más
-- débil que la dé.
theorem fixes_iff_cont (M : Model) (w0 : M.W) (s : M.D) (hE : M.E w0 s) :
    FixesContingent M w0 s ↔ M.Cont w0 s := by
  constructor
  · intro h
    cases h with
    | intro q hq =>
      cases hq.2.1 with
      | intro v hv => exact ⟨hE, v, hv.1, fun hs => hv.2 (hq.2.2 v hv.1 hs)⟩
  · intro hc
    exact ⟨fun v => M.E v s, hc.1, hc.2, fun _ _ h => h⟩

theorem hume_dictum_cont (M : Model) (w0 : M.W) (s : M.D) (hH : HumeDictumAt M w0 s)
    (hE : M.E w0 s) (y : M.D) (hy : y ≠ s) (hEy : M.E w0 y) : M.Cont w0 s := by
  cases hH y hy hEy with
  | intro v hv => exact ⟨hE, v, hv.1, hv.2.2⟩

def NatPrinciple (M : Model) (w0 : M.W) (s : M.D) : Prop :=
  ComposedOfContingent M w0 s ∨ CoupledToContingent M w0 s ∨ FixesContingent M w0 s ∨
  (HumeDictumAt M w0 s ∧ ∃ y, y ≠ s ∧ M.E w0 y)

theorem natPrinciple_cont (M : Model) (w0 : M.W) (s : M.D) (hE : M.E w0 s)
    (h : NatPrinciple M w0 s) : M.Cont w0 s := by
  cases h with
  | inl h => exact (fixes_iff_cont M w0 s hE).mp (coupled_fixes M w0 s (composed_coupled M w0 s h))
  | inr h =>
    cases h with
    | inl h => exact (fixes_iff_cont M w0 s hE).mp (coupled_fixes M w0 s h)
    | inr h =>
      cases h with
      | inl h => exact (fixes_iff_cont M w0 s hE).mp h
      | inr h =>
        cases h.2 with
        | intro y hy => exact hume_dictum_cont M w0 s h.1 hE y hy.1 hy.2

theorem stprem_from_naturalism (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hDep : STDependsOn M w0 ST st) (hE : M.E w0 st) (hN : NatPrinciple M w0 st) :
    STPrem M w0 ST st :=
  ⟨hDep, natPrinciple_cont M w0 st hE hN⟩

-- Precio de Oppy: un estado inicial NECESARIO es modalmente "delgado":
-- todo hecho que fija es necesario (constantes, condiciones iniciales,
-- distribución de chances incluidas).
theorem necessary_state_thin (M : Model) (w0 : M.W) (s : M.D) (hN : M.NecEx w0 s)
    (q : M.W → Prop) (hq : ∀ v, M.R w0 v → M.E v s → q v) : ∀ v, M.R w0 v → q v :=
  fun v hv => hq v hv (hN.2 v hv)

theorem oppy_price (M : Model) (w0 : M.W) (s : M.D) (hN : M.NecEx w0 s) :
    ¬ ComposedOfContingent M w0 s ∧ ¬ CoupledToContingent M w0 s ∧
    ¬ FixesContingent M w0 s ∧ (∀ y, y ≠ s → M.E w0 y → ¬ HumeDictumAt M w0 s) := by
  have nF : ¬ FixesContingent M w0 s := fun h =>
    necEx_not_cont M w0 s hN ((fixes_iff_cont M w0 s hN.1).mp h)
  refine ⟨fun h => nF (coupled_fixes M w0 s (composed_coupled M w0 s h)),
    fun h => nF (coupled_fixes M w0 s h), nF, fun y hy hEy hH => ?_⟩
  exact necEx_not_cont M w0 s hN (hume_dictum_cont M w0 s hH hN.1 y hy hEy)

-- Modelo compilado de Oppy (M3, u = estado inicial necesario): viola los
-- cuatro principios; hay un hecho físico contingente (existencia de a) que
-- el estado inicial NO fija.
theorem oppy_thin_model :
    M3.NecEx .w0 .u ∧ ST_m3 .w0 .u ∧
    ¬ ComposedOfContingent M3 .w0 .u ∧ ¬ CoupledToContingent M3 .w0 .u ∧
    ¬ FixesContingent M3 .w0 .u ∧ ¬ HumeDictumAt M3 .w0 .u ∧
    (∃ q : W3 → Prop, q .w0 ∧ (∃ v, ¬ q v) ∧ ¬ ∀ v, M3.E v .u → q v) := by
  have hN : M3.NecEx .w0 .u := ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
  have hp := oppy_price M3 .w0 .u hN
  exact ⟨hN, rfl, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2 .a (fun e => by cases e) trivial,
    ⟨fun v => E3 v .a, trivial, ⟨.w2, fun h => h⟩, fun h => h .w2 trivial⟩⟩

-- Los cuatro principios naturalistas (salvo composición, que requiere Part)
-- son consistentes con el núcleo y con un fundamento necesario NO ST.
theorem m3_cont_a : M3.Cont .w0 .a := ⟨trivial, .w2, trivial, fun h => h⟩

theorem naturalism_consistent_with_ground :
    M3.CoreAxioms .w0 ∧ STPrem M3 .w0 (fun _ x => x = .a) .a ∧
    CoupledToContingent M3 .w0 .a ∧ FixesContingent M3 .w0 .a ∧ HumeDictumAt M3 .w0 .a ∧
    (∃ X, M3.G .w0 X (M3.Cont .w0) ∧ ∀ x, X x → M3.NecEx .w0 x ∧ x ≠ .a) := by
  have hC : CoupledToContingent M3 .w0 .a := ⟨.a, m3_cont_a, fun _ _ h => h⟩
  refine ⟨m3_core, ⟨fun x hx => ?_, m3_cont_a⟩, hC, coupled_fixes M3 .w0 .a hC, ?_,
    ⟨_, m3_G_cont, fun x hx => ?_⟩⟩
  · have e : x = .a := hx
    rw [e]
    exact ⟨trivial, fun _ h => h⟩
  · intro y hy _
    cases y with
    | u => exact ⟨.w2, trivial, trivial, fun h => h⟩
    | a => exact (hy rfl).elim
    | b => exact ⟨.w2, trivial, trivial, fun h => h⟩
  · have e : x = .u := hx
    rw [e]
    exact ⟨⟨trivial, fun v _ => by cases v <;> exact trivial⟩, fun h => by cases h⟩

-- ============================================================
-- 56. PATCHWORK: dilema de Dana–Schmid formalizado
-- ============================================================
-- (i) Compañero en culpa FINITO: 16 (o n ≥ 1) "Bulbs" en círculo, cada uno
-- ON sii ningún Bulb a su izquierda (transitiva) está ON: inconsistente sin
-- ningún infinito.
def CycLeft (n j i : Nat) : Prop := ∃ k, 0 < k ∧ (j + k) % n = i % n

theorem cycLeft_refl (n i : Nat) (hn : 0 < n) : CycLeft n i i :=
  ⟨n, hn, Nat.add_mod_right i n⟩

theorem bulbs_loop_inconsistent (n : Nat) (hn : 0 < n) :
    ¬ ∃ f : Nat → Prop, ∀ i, i < n → (f i ↔ ∀ j, j < n → CycLeft n j i → ¬ f j) := by
  intro h
  cases h with
  | intro f hf =>
    have hno : ∀ i, i < n → ¬ f i :=
      fun i hi h => ((hf i hi).mp h) i hi (cycLeft_refl n i hn) h
    exact hno 0 hn ((hf 0 hn).mpr (fun j hj _ => hno j hj))

-- Respuesta finitista: el lazo es un ciclo causal y el finitismo causal
-- (CausalPatchwork) ya lo excluye.
theorem causal_loop_excluded (n : Nat) (hn : 0 < n)
    (hP : CausalPatchwork (fun j i => CycLeft n j i)) : False :=
  grim_reaper_inconsistent (hP ⟨fun _ => 0, fun _ => cycLeft_refl n 0 hn⟩)

-- (ii) Recombinación RESTRINGIDA a arreglos causalmente bien fundados
-- (toda cadena de segadores posteriores tiene un último).
def WFArr (a : Nat → Mech) : Prop :=
  ∀ n, (∃ m, n < m ∧ a m = .grim) → ∃ m, n < m ∧ a m = .grim ∧ ∀ k, m < k → a k ≠ .grim

def RestrictedRecomb (F : PatchFrame) : Prop :=
  (∃ w, F.InfPast w) → ∀ a : Nat → Mech, (∀ n, ∃ w, F.mech w n = a n) → WFArr a →
    ∃ w, F.InfPast w ∧ ∀ n, F.mech w n = a n

def lastFire (a : Nat → Mech) : Nat → Prop :=
  fun n => a n = .grim ∧ ∀ m, n < m → a m ≠ .grim

theorem lastFire_lawful (a : Nat → Mech) (hW : WFArr a) :
    ∀ n, MechSat (a n) n (lastFire a) := by
  intro n
  cases hn : a n with
  | grim =>
    show (lastFire a n ↔ ∀ m, n < m → ¬ lastFire a m)
    constructor
    · intro h m hm hm'
      exact h.2 m hm hm'.1
    · intro h
      refine ⟨hn, fun m hm ham => ?_⟩
      cases hW n ⟨m, hm, ham⟩ with
      | intro m' hm' => exact h m' hm'.1 ⟨hm'.2.1, hm'.2.2⟩
  | idle =>
    show ¬ lastFire a n
    intro h
    have e := h.1
    rw [hn] at e
    cases e

-- Marco de TODOS los mundos legales; pasado infinito en todos.
def FR : PatchFrame where
  W := {p : (Nat → Mech) × (Nat → Prop) // ∀ n, MechSat (p.1 n) n p.2}
  InfPast := fun _ => True
  mech := fun w => w.val.1
  fire := fun w => w.val.2

theorem fr_lawful : Lawful FR := fun w n => w.property n

theorem fr_locally_grim : LocallyPossible FR .grim :=
  fun n => ⟨⟨(mechF n, fun m => m = n), fun m => fn_lawful_nat n m⟩, mechF_eq n⟩

theorem fr_restricted : RestrictedRecomb FR :=
  fun _ a _ hW => ⟨⟨(a, lastFire a), lastFire_lawful a hW⟩, trivial, fun _ => rfl⟩

theorem allGrim_not_WF : ¬ WFArr (fun _ => .grim) := by
  intro h
  cases h 0 ⟨1, Nat.zero_lt_one, rfl⟩ with
  | intro m hm => exact hm.2.2 (m + 1) (Nat.lt_succ_self m) rfl

-- DILEMA: (a) el patchwork irrestricto, en versión finita circular, ya
-- produce imposibles (Bulbs); (b) restringido a arreglos bien fundados es
-- consistente con pasado infinito, ley local y segador localmente posible
-- (FR), porque el arreglo del Grim Reaper no es bien fundado. El argumento
-- GR necesita el patchwork irrestricto, o bien asumir finitismo causal.
theorem dana_schmid_dilemma :
    (∀ n, 0 < n → ¬ ∃ f : Nat → Prop, ∀ i, i < n → (f i ↔ ∀ j, j < n → CycLeft n j i → ¬ f j)) ∧
    (Lawful FR ∧ (∃ w, FR.InfPast w) ∧ LocallyPossible FR .grim ∧ RestrictedRecomb FR) ∧
    ¬ WFArr (fun _ => .grim) ∧ ¬ Recombination FR := by
  have hW : ∃ w, FR.InfPast w := ⟨⟨(mechF 0, fun m => m = 0), fun m => fn_lawful_nat 0 m⟩, trivial⟩
  exact ⟨bulbs_loop_inconsistent, ⟨fr_lawful, hW, fr_locally_grim, fr_restricted⟩,
    allGrim_not_WF, fun hR => fine_patchwork_no_infinite_past FR fr_lawful hR fr_locally_grim hW⟩

-- Versión Koons (una sola muestra + marco con espacio): mismo resultado que §42.
def KoonsPatch (F : PatchFrame) : Prop :=
  (∃ w1 n, F.mech w1 n = .grim) → (∃ w2, F.InfPast w2) →
    ∃ w3, F.InfPast w3 ∧ ∀ n, F.mech w3 n = .grim

theorem koons_patch_no_inf_past (F : PatchFrame) (hL : Lawful F) (hK : KoonsPatch F)
    (hS : ∃ w1 n, F.mech w1 n = .grim) : ¬ ∃ w, F.InfPast w := by
  intro hI
  cases hK hS hI with
  | intro w hw =>
    exact grim_reaper_inconsistent ⟨F.fire w, fun n => by
      have h := hL w n
      rw [hw.2 n] at h
      exact h⟩

-- ============================================================
-- 57. DELLA ROCCA: PSR sobre distinciones ⇒ no hay distinciones
-- ============================================================
-- Si toda distinción se explica por otra distinción en un orden
-- explicativo bien fundado, no hay distinciones (0 axiomas).
theorem della_rocca_no_distinctions {F : Type} (ex : F → F → Prop) (hWF : WellFounded ex)
    (Dist : F → Prop) (hPSR : ∀ d, Dist d → ∃ e, ex e d ∧ Dist e) : ∀ d, ¬ Dist d := by
  intro d
  induction (hWF.apply d) with
  | intro d _ ih =>
    intro hd
    cases hPSR d hd with
    | intro e he => exact ih e he.1 he.2

-- Precio: ese PSR es incompatible con el núcleo (que fuerza la distinción
-- necesario/contingente). F*+ restringe el PSR a lo contingente: las
-- distinciones entre necesarios quedan autónomas (Dasgupta).
theorem della_rocca_vs_core (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) {F : Type}
    (ex : F → F → Prop) (hWF : WellFounded ex) (Dist : F → Prop) (enc : M.D → M.D → F)
    (hEnc : ∀ x y, x ≠ y → Dist (enc x y)) (hPSR : ∀ d, Dist d → ∃ e, ex e d ∧ Dist e) :
    False := by
  cases Model.theorem1b_pure_necessary_ground M w0 ax with
  | intro X hX =>
    cases hX.2.1 with
    | intro x hx =>
      cases ax.A1 with
      | intro c hc =>
        have hne : x ≠ c := fun e => by
          rw [e] at hx
          exact necEx_not_cont M w0 c (hX.2.2.1 c hx) hc
        exact della_rocca_no_distinctions ex hWF Dist hPSR _ (hEnc x c hne)

theorem fstar_psr_restricted_escape :
    M3.CoreAxioms .w0 ∧ D3.u ≠ D3.a ∧ ¬ ∃ X, M3.G .w0 X (fun y => y = .u) := by
  refine ⟨m3_core, (fun e => by cases e), ?_⟩
  intro h
  cases h with
  | intro X hX => exact (hX.2.2 .u rfl).2 rfl

-- ============================================================
-- 58. INVARIANCIA BAJO p-MORFISMOS QUE PRESERVAN G
-- ============================================================
-- fW: p-morfismo sobreyectivo de marcos; fD: biyección de dominios;
-- E y G se transportan. (Limitación: dominio biyectivo, no contracción.)
structure PMor (M N : Model) where
  fW : M.W → N.W
  fD : M.D → N.D
  gD : N.D → M.D
  gf : ∀ x, gD (fD x) = x
  fg : ∀ y, fD (gD y) = y
  surj : ∀ w', ∃ w, fW w = w'
  forth : ∀ w v, M.R w v → N.R (fW w) (fW v)
  back : ∀ w v', N.R (fW w) v' → ∃ v, M.R w v ∧ fW v = v'
  hE : ∀ w x, M.E w x ↔ N.E (fW w) (fD x)
  hG : ∀ w X Y, M.G w X Y ↔ N.G (fW w) (fun y => X (gD y)) (fun y => Y (gD y))

namespace PMor

theorem E' {M N : Model} (p : PMor M N) (w : M.W) (y : N.D) :
    N.E (p.fW w) y ↔ M.E w (p.gD y) := by
  have h := p.hE w (p.gD y)
  rw [p.fg] at h
  exact h.symm

theorem cont {M N : Model} (p : PMor M N) (w : M.W) (x : M.D) :
    M.Cont w x ↔ N.Cont (p.fW w) (p.fD x) := by
  constructor
  · intro h
    cases h.2 with
    | intro v hv =>
      exact ⟨(p.hE w x).mp h.1, p.fW v, p.forth w v hv.1, fun h' => hv.2 ((p.hE v x).mpr h')⟩
  · intro h
    cases h.2 with
    | intro v' hv' =>
      cases p.back w v' hv'.1 with
      | intro v hv =>
        refine ⟨(p.hE w x).mpr h.1, v, hv.1, fun h' => hv'.2 ?_⟩
        rw [← hv.2]
        exact (p.hE v x).mp h'

theorem cont' {M N : Model} (p : PMor M N) (w : M.W) (y : N.D) :
    N.Cont (p.fW w) y ↔ M.Cont w (p.gD y) := by
  have h := p.cont w (p.gD y)
  rw [p.fg] at h
  exact h.symm

theorem nec {M N : Model} (p : PMor M N) (w : M.W) (x : M.D) :
    M.NecEx w x ↔ N.NecEx (p.fW w) (p.fD x) := by
  constructor
  · intro h
    refine ⟨(p.hE w x).mp h.1, fun v' hv' => ?_⟩
    cases p.back w v' hv' with
    | intro v hv =>
      rw [← hv.2]
      exact (p.hE v x).mp (h.2 v hv.1)
  · intro h
    exact ⟨(p.hE w x).mpr h.1, fun v hv => (p.hE v x).mpr (h.2 (p.fW v) (p.forth w v hv))⟩

theorem G' {M N : Model} (p : PMor M N) (w : M.W) (X Y : N.D → Prop) :
    N.G (p.fW w) X Y ↔ M.G w (fun x => X (p.fD x)) (fun x => Y (p.fD x)) := by
  have h : M.G w (fun x => X (p.fD x)) (fun x => Y (p.fD x)) ↔
      N.G (p.fW w) (fun y => X (p.fD (p.gD y))) (fun y => Y (p.fD (p.gD y))) := p.hG w _ _
  have eX : (fun y => X (p.fD (p.gD y))) = X := funext fun y => by rw [p.fg]
  have eY : (fun y => Y (p.fD (p.gD y))) = Y := funext fun y => by rw [p.fg]
  rw [eX, eY] at h
  exact h.symm

theorem core_iff {M N : Model} (p : PMor M N) (w0 : M.W) :
    M.CoreAxioms w0 ↔ N.CoreAxioms (p.fW w0) := by
  constructor
  · intro ax
    refine ⟨?_, ?_, ?_⟩
    · cases ax.A1 with
      | intro x hx => exact ⟨p.fD x, (p.cont w0 x).mp hx⟩
    · intro Y' hNE hAll
      have hNE' : ∃ x, Y' (p.fD x) := by
        cases hNE with
        | intro y hy => exact ⟨p.gD y, by rw [p.fg]; exact hy⟩
      cases ax.A2 (fun x => Y' (p.fD x)) hNE' (fun x hx => (p.cont w0 x).mpr (hAll _ hx)) with
      | intro X hX =>
        have h : N.G (p.fW w0) (fun y => X (p.gD y)) (fun y => Y' (p.fD (p.gD y))) :=
          (p.hG w0 X _).mp hX
        have eY : (fun y => Y' (p.fD (p.gD y))) = Y' := funext fun y => by rw [p.fg]
        rw [eY] at h
        exact ⟨_, h⟩
    · intro w' X' Y' hG
      cases p.surj w' with
      | intro w hw =>
        rw [← hw] at hG
        rw [← hw]
        have h3 := ax.A3 w _ _ ((p.G' w X' Y').mp hG)
        refine ⟨?_, fun y hy => ?_, fun y hy => ?_, fun y hx hy => ?_⟩
        · cases h3.1 with
          | intro x hx => exact ⟨p.fD x, hx⟩
        · exact (p.E' w y).mpr (h3.2.1 (p.gD y) (show X' (p.fD (p.gD y)) by rw [p.fg]; exact hy))
        · exact (p.E' w y).mpr (h3.2.2.1 (p.gD y) (show Y' (p.fD (p.gD y)) by rw [p.fg]; exact hy))
        · exact h3.2.2.2 (p.gD y) (show X' (p.fD (p.gD y)) by rw [p.fg]; exact hx)
            (show Y' (p.fD (p.gD y)) by rw [p.fg]; exact hy)
  · intro ax
    refine ⟨?_, ?_, ?_⟩
    · cases ax.A1 with
      | intro y hy => exact ⟨p.gD y, (p.cont' w0 y).mp hy⟩
    · intro Y hNE hAll
      have hNE' : ∃ y, Y (p.gD y) := by
        cases hNE with
        | intro x hx => exact ⟨p.fD x, by rw [p.gf]; exact hx⟩
      cases ax.A2 (fun y => Y (p.gD y)) hNE' (fun y hy => (p.cont' w0 y).mpr (hAll _ hy)) with
      | intro X' hX' =>
        have h : M.G w0 (fun x => X' (p.fD x)) (fun x => Y (p.gD (p.fD x))) :=
          (p.G' w0 X' _).mp hX'
        have eY : (fun x => Y (p.gD (p.fD x))) = Y := funext fun x => by rw [p.gf]
        rw [eY] at h
        exact ⟨_, h⟩
    · intro w X Y hG
      have h3 := ax.A3 (p.fW w) _ _ ((p.hG w X Y).mp hG)
      refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx hy => ?_⟩
      · cases h3.1 with
        | intro y hy => exact ⟨p.gD y, hy⟩
      · exact (p.hE w x).mpr (h3.2.1 (p.fD x) (show X (p.gD (p.fD x)) by rw [p.gf]; exact hx))
      · exact (p.hE w x).mpr (h3.2.2.1 (p.fD x) (show Y (p.gD (p.fD x)) by rw [p.gf]; exact hx))
      · exact h3.2.2.2 (p.fD x) (show X (p.gD (p.fD x)) by rw [p.gf]; exact hx)
          (show Y (p.gD (p.fD x)) by rw [p.gf]; exact hy)

end PMor

-- Corolario: el teorema del fundamento necesario se transfiere a lo largo
-- de cualquier p-morfismo (en ambos sentidos).
theorem pmor_transfer_ground {M N : Model} (p : PMor M N) (w0 : M.W)
    (ax : N.CoreAxioms (p.fW w0)) :
    ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ u, X u) ∧ ∀ u, X u → M.NecEx w0 u :=
  match Model.theorem1b_pure_necessary_ground M w0 ((p.core_iff w0).mpr ax) with
  | ⟨X, h⟩ => ⟨X, h.1, h.2.1, h.2.2.1⟩

-- ============================================================
-- 59. BRECHA DE AGENCIA
-- ============================================================
-- Premisas mínimas: (Dic) dicotomía de Swinburne: todo poder indeterminista
-- es azar objetivo o agencia; (ChST) el azar objetivo requiere un portador
-- espaciotemporal (propensión física).
def Dichotomy (M : Model) (w0 : M.W) (Chancy Agential : (M.D → Prop) → Prop) : Prop :=
  ∀ X, M.IndeterministicPower w0 X (M.Cont w0) → Chancy X ∨ Agential X
def ChanceNeedsST (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy : (M.D → Prop) → Prop) : Prop :=
  ∀ X, Chancy X → ∃ x, X x ∧ ST w0 x

theorem agency_from_dichotomy (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hA3 : M.AxA3) (hST : STPrem M w0 ST st) (hD : WeakPSR_Diag M w0)
    (hInh : GroundInheritance M w0) (Chancy Agential : (M.D → Prop) → Prop)
    (hDic : Dichotomy M w0 Chancy Agential) (hCh : ChanceNeedsST M w0 ST Chancy) :
    ∃ X, M.IndeterministicPower w0 X (M.Cont w0) ∧
      (∀ x, X x → M.NecEx w0 x ∧ ¬ ST w0 x) ∧ Agential X ∧ ¬ Chancy X := by
  have ax : M.CoreAxioms w0 := ⟨⟨st, hST.2⟩, diag_PSR_to_A2 M w0 hInh hD, hA3⟩
  have hSC := st_implies_cont_derived M w0 ST st hST.1 hST.2
  cases Model.theorem2c_indeterministic_power M w0 ax with
  | intro X hX =>
    have hNS : ∀ x, X x → M.NecEx w0 x ∧ ¬ ST w0 x :=
      fun x hx => ⟨hX.2 x hx, fun hs => necEx_not_cont M w0 x (hX.2 x hx) (hSC x hs)⟩
    have nC : ¬ Chancy X := fun h => by
      cases hCh X h with
      | intro x hx => exact (hNS x hx.1).2 hx.2
    cases hDic X hX.1 with
    | inl h => exact absurd h nC
    | inr h => exact ⟨X, hX.1, hNS, h, nC⟩

def ST_a : W3 → D3 → Prop := fun _ x => x = .a

theorem m3_stprem_a : STPrem M3 .w0 ST_a .a := naturalism_consistent_with_ground.2.1

-- Contramodelo 1: sin ChST (azar no físico), todo lo demás vale, no hay agencia
-- (Agential ≡ False).
theorem agency_needs_chance_premise :
    M3.AxA3 ∧ STPrem M3 .w0 ST_a .a ∧ WeakPSR_Diag M3 .w0 ∧ GroundInheritance M3 .w0 ∧
    Dichotomy M3 .w0 (fun _ => True) (fun _ => False) ∧
    ¬ ChanceNeedsST M3 .w0 ST_a (fun _ => True) := by
  refine ⟨m3_core.A3, m3_stprem_a, diag_of_A2 M3 .w0 m3_core.A2 m3_core.A3,
    inheritance_of_A2 M3 .w0 m3_core.A2, fun _ _ => Or.inl trivial, ?_⟩
  intro h
  cases h (fun x => x = .u) trivial with
  | intro x hx =>
    have e1 : x = .u := hx.1
    have e2 : x = .a := hx.2
    rw [e1] at e2
    cases e2

-- Contramodelo 2: sin la dicotomía, ChST vale (vacuamente) y no hay agencia.
theorem agency_needs_dichotomy :
    ChanceNeedsST M3 .w0 ST_a (fun _ => False) ∧
    ¬ Dichotomy M3 .w0 (fun _ => False) (fun _ => False) := by
  refine ⟨fun _ h => h.elim, fun h => ?_⟩
  cases Model.theorem2c_indeterministic_power M3 .w0 m3_core with
  | intro X hX =>
    cases h X hX.1 with
    | inl h => exact h
    | inr h => exact h

-- Oppy satisface AMBAS premisas de agencia (su azar tiene portador ST);
-- lo único que bloquea la agencia en su modelo es, otra vez, STPrem.
theorem oppy_satisfies_agency_premises :
    Dichotomy M3 .w0 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) (fun _ => False) ∧
    ChanceNeedsST M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) ∧
    ¬ STPrem M3 .w0 ST_m3 .u := by
  refine ⟨fun X hX => Or.inl ?_, fun _ h => h, (mutant_noST (fun _ _ => False)).2.1⟩
  cases (m3_core.A3 .w0 X _ hX.1).1 with
  | intro x hx => exact ⟨x, hx, (hX.1.1 x).mp hx⟩

-- ============================================================
-- 60. ENCIERRO v3.7 (lista final) + tabla de mutantes completa
-- ============================================================
def UncausedClause37 (M : Model) (w0 : M.W) (r : M.D → M.D → Prop) : Prop :=
  UncausedClause M w0 r ∨ (Cut M w0 ∧ UniqueGM M w0)

def Target37 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop :=
  Target35 M w0 ST ∧ ¬ M.NecessitatingGrounding w0 ∧
  ∃ X, M.IndeterministicPower w0 X (M.Cont w0) ∧ ∀ x, X x → M.NecEx w0 x ∧ ¬ ST w0 x

theorem uc35_to_37 (M : Model) (w0 : M.W) (r : M.D → M.D → Prop)
    (h : UncausedClause M w0 r) : UncausedClause37 M w0 r := Or.inl h

theorem encierro_v37 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (r : M.D → M.D → Prop)
    (hA3 : M.AxA3) (hST : STPrem M w0 ST st) (hD : WeakPSR_Diag M w0)
    (hInh : GroundInheritance M w0) (hU : UncausedClause37 M w0 r) : Target37 M w0 ST := by
  have ax : M.CoreAxioms w0 := ⟨⟨st, hST.2⟩, diag_PSR_to_A2 M w0 hInh hD, hA3⟩
  have hSC := st_implies_cont_derived M w0 ST st hST.1 hST.2
  have nST : ∀ x, M.NecEx w0 x → ¬ ST w0 x :=
    fun x hn hs => necEx_not_cont M w0 x hn (hSC x hs)
  have T35 : Target35 M w0 ST := by
    cases hU with
    | inl h => exact encierro_v35 M w0 ST st r hA3 hST hD hInh h
    | inr h =>
      refine ⟨?_, ?_⟩
      · cases Model.theorem1b_pure_necessary_ground M w0 ax with
        | intro X hX =>
          exact ⟨X, hX.1, hX.2.1, fun x hx => ⟨hX.2.2.1 x hx, nST x (hX.2.2.1 x hx)⟩⟩
      · cases routeC M w0 ax h.1 h.2 with
        | intro u hu => exact ⟨u, hu.1, hu.2.1, hu.2.2, nST u hu.2.1⟩
  refine ⟨T35, Model.theorem2a_no_necessitating_grounding M w0 ax, ?_⟩
  cases Model.theorem2c_indeterministic_power M w0 ax with
  | intro X hX => exact ⟨X, hX.1, fun x hx => ⟨hX.2 x hx, nST x (hX.2 x hx)⟩⟩

-- Variante naturalista: STPrem sustituida por premisas que acepta el naturalista.
theorem encierro_v37_naturalist (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (r : M.D → M.D → Prop) (hA3 : M.AxA3) (hDep : STDependsOn M w0 ST st)
    (hE : M.E w0 st) (hN : NatPrinciple M w0 st) (hD : WeakPSR_Diag M w0)
    (hInh : GroundInheritance M w0) (hU : UncausedClause37 M w0 r) : Target37 M w0 ST :=
  encierro_v37 M w0 ST st r hA3 (stprem_from_naturalism M w0 ST st hDep hE hN) hD hInh hU

theorem encierro_v37_disjunctive (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (r : M.D → M.D → Prop) (hT : ¬ Target37 M w0 ST) :
    ¬ M.AxA3 ∨ ¬ STPrem M w0 ST st ∨ ¬ WeakPSR_Diag M w0 ∨ ¬ GroundInheritance M w0 ∨
    ¬ UncausedClause37 M w0 r := by
  apply Classical.byContradiction
  intro hNo
  apply hT
  exact encierro_v37 M w0 ST st r
    (Classical.byContradiction fun h => hNo (Or.inl h))
    (Classical.byContradiction fun h => hNo (Or.inr (Or.inl h)))
    (Classical.byContradiction fun h => hNo (Or.inr (Or.inr (Or.inl h))))
    (Classical.byContradiction fun h => hNo (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    (Classical.byContradiction fun h => hNo (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem mc_not_cut : ¬ Cut MC .w0 := by
  intro h
  have hG1 : MC.G .w0 (fun x => x = .u1) (MC.Cont .w0) :=
    ⟨rfl, Or.inl ⟨fun _ => Iff.rfl, fun y => ⟨mc_cont y, fun e => by rw [e]; exact mc_cont_a⟩⟩⟩
  have hG2 : MC.G .w0 (fun x => x = .u2) (fun y => y = .u1) :=
    ⟨rfl, Or.inr (Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩)⟩
  have hc := h _ _ .u1 hG1 rfl hG2
  cases hc.2 with
  | inl g =>
    have e := (g.1 .u2).mp (Or.inr rfl)
    cases e
  | inr g =>
    cases g with
    | inl g => have e := (g.2 .a).mp mc_cont_a; cases e
    | inr g => have e := (g.2 .a).mp mc_cont_a; cases e

-- Tabla completa: cada fila = un modelo donde falla EXACTAMENTE una premisa,
-- valen las otras cuatro y falla la conclusión.
theorem mutant_kill_table_v37 :
    (¬ MU_self.AxA3 ∧ STPrem MU_self .w0 (STall MU_self) () ∧ WeakPSR_Diag MU_self .w0 ∧
      GroundInheritance MU_self .w0 ∧ UncausedClause37 MU_self .w0 (fun _ _ => False) ∧
      ¬ Target37 MU_self .w0 (STall MU_self)) ∧
    (M3.AxA3 ∧ ¬ STPrem M3 .w0 ST_m3 .u ∧ WeakPSR_Diag M3 .w0 ∧ GroundInheritance M3 .w0 ∧
      UncausedClause37 M3 .w0 (fun _ _ => False) ∧ ¬ Target37 M3 .w0 ST_m3) ∧
    (MU0.AxA3 ∧ STPrem MU0 .w0 (STall MU0) () ∧ ¬ WeakPSR_Diag MU0 .w0 ∧
      GroundInheritance MU0 .w0 ∧ UncausedClause37 MU0 .w0 (fun _ _ => False) ∧
      ¬ Target37 MU0 .w0 (STall MU0)) ∧
    (MI.AxA3 ∧ STPrem MI .w0 (fun _ x => x = .a) .a ∧ WeakPSR_Diag MI .w0 ∧
      ¬ GroundInheritance MI .w0 ∧ UncausedClause37 MI .w0 (fun _ _ => False) ∧
      ¬ Target37 MI .w0 (fun _ x => x = .a)) ∧
    (MC.AxA3 ∧ STPrem MC .w0 (fun _ x => x = .a) .a ∧ WeakPSR_Diag MC .w0 ∧
      GroundInheritance MC .w0 ∧ ¬ UncausedClause37 MC .w0 (fun _ _ => False) ∧
      ¬ Target37 MC .w0 (fun _ x => x = .a)) := by
  have k1 := mutant_noA3 (fun _ _ => False)
  have k2 := mutant_noST (fun _ _ => False)
  have k3 := mutant_noDiag (fun _ _ => False)
  have k4 := mutant_noInheritance (fun _ _ => False)
  have k5 := mutant_noUncaused (fun _ _ => False)
  exact ⟨⟨k1.1, k1.2.1, k1.2.2.1, k1.2.2.2.1, Or.inl k1.2.2.2.2.1, fun h => k1.2.2.2.2.2 h.1⟩,
    ⟨k2.1, k2.2.1, k2.2.2.1, k2.2.2.2.1, Or.inl k2.2.2.2.2.1, fun h => k2.2.2.2.2.2 h.1⟩,
    ⟨k3.1, k3.2.1, k3.2.2.1, k3.2.2.2.1, Or.inl k3.2.2.2.2.1, fun h => k3.2.2.2.2.2 h.1⟩,
    ⟨k4.1, k4.2.1, k4.2.2.1, k4.2.2.2.1, Or.inl k4.2.2.2.2.1, fun h => k4.2.2.2.2.2 h.1⟩,
    ⟨k5.1, k5.2.1, k5.2.2.1, k5.2.2.2.1,
      fun h => by
        cases h with
        | inl h => exact k5.2.2.2.2.1 h
        | inr h => exact mc_not_cut h.1,
      fun h => k5.2.2.2.2.2 h.1⟩⟩

-- ############################################################
-- v3.7b — FUENTE ÚNICA MODAL e INFINITUD (iteradas al estándar de "no causado")
-- ############################################################

-- ============================================================
-- 62. FUENTE ÚNICA (Flint–Freddoso: poder sobre estados POSIBLES)
-- ============================================================
-- Poder = fundamentar. Iteraciones:
--  It.1 fuente única sobre TODA pluralidad: imposible (A3) — `source_over_all_impossible`.
--  It.2 u está en un fundamento de TODA pluralidad contingente: `SourcePart`.
--  It.3 u es fuente ÚNICA: `SoleSource` (X = {u}).
--  It.4 modal: en todo mundo accesible: `ModalSourcePart` (§63).
def DistDown (M : Model) (w0 : M.W) : Prop :=
  ∀ X Y Y0, M.G w0 X Y → (∃ y, Y0 y) → (∀ y, Y0 y → Y y) → M.G w0 X Y0
def SourcePart (M : Model) (w0 : M.W) (u : M.D) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → ∃ X, M.G w0 X Y ∧ X u
def SoleSource (M : Model) (w0 : M.W) (u : M.D) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) →
    ∃ X, M.G w0 X Y ∧ ∀ x, X x ↔ x = u
def UniqueNec (M : Model) (w0 : M.W) : Prop :=
  ∀ x y, M.NecEx w0 x → M.NecEx w0 y → x = y

-- It.1: la variante más fuerte es imposible (0 axiomas).
theorem source_over_all_impossible (M : Model) (w0 : M.W) (hA3 : M.AxA3) (u : M.D) :
    ¬ ∀ Y : M.D → Prop, (∃ y, Y y) → ∃ X, M.G w0 X Y ∧ X u := by
  intro h
  cases h (fun y => y = u) ⟨u, rfl⟩ with
  | intro X hX => exact (hA3 w0 X _ hX.1).2.2.2 u hX.2 rfl

-- It.2 constructiva (0 axiomas): el fundamento PLURAL de Cont fundamenta
-- toda pluralidad contingente; sus miembros son necesarios en sentido ¬¬.
theorem source_plural_constructive (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hDD : DistDown M w0) :
    ∃ X, (∃ u, X u) ∧ (∀ u, X u → M.NecExConstructive w0 u) ∧
      ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → M.G w0 X Y :=
  match Model.theorem1a_constructive_ground M w0 ax with
  | ⟨X, hG, hne, hnec, _⟩ => ⟨X, hne, hnec, fun Y hY hAll => hDD X _ Y hG hY hAll⟩

theorem sourcePart_constructive (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hDD : DistDown M w0) : ∃ u, M.NecExConstructive w0 u ∧ SourcePart M w0 u :=
  match source_plural_constructive M w0 ax hDD with
  | ⟨X, ⟨u, hu⟩, hnec, hall⟩ => ⟨u, hnec u hu, fun Y hY hAll => ⟨X, hall Y hY hAll, hu⟩⟩

-- It.3: fuente única. Premisas: núcleo + UniqueGM + DistDown. Marco R arbitrario.
theorem soleSource_derived (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hU : UniqueGM M w0) (hDD : DistDown M w0) :
    ∃ u, M.NecEx w0 u ∧ SoleSource M w0 u := by
  cases ax.A2 (M.Cont w0) ax.A1 (fun _ h => h) with
  | intro X0 hX0 =>
    cases (ax.A3 w0 X0 _ hX0).1 with
    | intro u hu =>
      have hgu : GM M w0 u := ⟨X0, hX0, hu⟩
      refine ⟨u, gm_nec M w0 ax u hgu, fun Y hY hAll => ⟨X0, hDD X0 _ Y hX0 hY hAll, fun x => ?_⟩⟩
      constructor
      · intro hx
        exact hU x u ⟨X0, hX0, hx⟩ hgu
      · intro e
        rw [e]
        exact hu

theorem uniqueGM_of_uniqueNec (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (h : UniqueNec M w0) : UniqueGM M w0 :=
  fun x y hx hy => h x y (gm_nec M w0 ax x hx) (gm_nec M w0 ax y hy)

theorem uniqueNec_of_noBrute (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hN : M.NoContingentGroundsNecessary w0) (hNB : M.NoBruteNecessaryMultiplicity w0) :
    UniqueNec M w0 :=
  match uncaused_routeA M w0 ax hN hNB with
  | ⟨_, hu⟩ => fun x y hx hy => (hu.2.1 x hx).trans (hu.2.1 y hy).symm

-- COSTE de negar la fuente única (con necesario único): alguna pluralidad
-- contingente está fundamentada SIN el fundamento último, por una pluralidad
-- que contiene un existente no necesario.
theorem sourcePart_denial_cost (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (u : M.D)
    (hUN : ∀ x, M.NecEx w0 x → x = u) (hNo : ¬ SourcePart M w0 u) :
    ∃ (Y X' : M.D → Prop), (∃ y, Y y) ∧ (∀ y, Y y → M.Cont w0 y) ∧ M.G w0 X' Y ∧ ¬ X' u ∧
      ∃ x, X' x ∧ M.E w0 x ∧ ¬ M.NecEx w0 x := by
  apply Classical.byContradiction
  intro hC
  apply hNo
  intro Y hY hAll
  cases ax.A2 Y hY hAll with
  | intro X' hX' =>
    apply Classical.byContradiction
    intro hNX
    apply hC
    have h3 := ax.A3 w0 X' Y hX'
    have hnu : ¬ X' u := fun hu => hNX ⟨X', hX', hu⟩
    cases h3.1 with
    | intro x hx =>
      refine ⟨Y, X', hY, hAll, hX', hnu, x, hx, h3.2.1 x hx, fun hn => hnu ?_⟩
      rw [← hUN x hn]
      exact hx

-- ============================================================
-- 63. MODAL (todo mundo accesible) e INFINITUD (Aquino / Clarke)
-- ============================================================
def ModalSourcePart (M : Model) (w0 : M.W) (u : M.D) : Prop := ∀ v, M.R w0 v → SourcePart M v u
def NecNec (M : Model) (w0 : M.W) (u : M.D) : Prop := ∀ v, M.R w0 v → M.NecEx v u
-- Clarke: "una necesidad que no es la misma en todas partes es sólo consecuencial".
def AbsNec (M : Model) (u : M.D) : Prop := ∀ w v, M.R w v → M.E w u → M.E v u
def TransR (M : Model) : Prop := ∀ a b c, M.R a b → M.R b c → M.R a c

def Reach (M : Model) : Nat → M.W → M.W → Prop
  | 0, w, v => w = v
  | n + 1, w, v => ∃ z, M.R w z ∧ Reach M n z v

-- Infinitud de Clarke: existe en todo mundo alcanzable por cualquier cadena finita.
def Unlimited (M : Model) (w0 : M.W) (u : M.D) : Prop := ∀ n v, Reach M n w0 v → M.E v u

theorem reach_absNec (M : Model) (u : M.D) (hA : AbsNec M u) :
    ∀ n w v, M.E w u → Reach M n w v → M.E v u := by
  intro n
  induction n with
  | zero =>
    intro w v hE h
    have e : w = v := h
    rw [← e]
    exact hE
  | succ n ih =>
    intro w v hE h
    cases h with
    | intro z hz => exact ih z v (hA w z hz.1 hE) hz.2

theorem unlimited_of_absNec (M : Model) (w0 : M.W) (u : M.D) (hE : M.E w0 u)
    (hA : AbsNec M u) : Unlimited M w0 u :=
  fun n v h => reach_absNec M u hA n w0 v hE h

theorem reach_succ_trans (M : Model) (hT : TransR M) :
    ∀ n w v, Reach M (n + 1) w v → M.R w v := by
  intro n
  induction n with
  | zero =>
    intro w v h
    cases h with
    | intro z hz =>
      have e : z = v := hz.2
      rw [← e]
      exact hz.1
  | succ n ih =>
    intro w v h
    cases h with
    | intro z hz => exact hT w z v hz.1 (ih z v hz.2)

theorem unlimited_of_trans (M : Model) (w0 : M.W) (u : M.D) (hN : M.NecEx w0 u)
    (hT : TransR M) : Unlimited M w0 u := by
  intro n v h
  cases n with
  | zero =>
    have e : w0 = v := h
    rw [← e]
    exact hN.1
  | succ n => exact hN.2 v (reach_succ_trans M hT n w0 v h)

theorem necNec_of_absNec (M : Model) (w0 : M.W) (u : M.D) (hN : M.NecEx w0 u)
    (hA : AbsNec M u) : NecNec M w0 u :=
  fun v hv => ⟨hN.2 v hv, fun z hz => hA v z hz (hN.2 v hv)⟩

theorem necNec_of_trans (M : Model) (w0 : M.W) (u : M.D) (hN : M.NecEx w0 u)
    (hT : TransR M) : NecNec M w0 u :=
  fun v hv => ⟨hN.2 v hv, fun z hz => hN.2 z (hT _ _ _ hv hz)⟩

-- Fuente única modal: premisas por mundo + NecNec (instancia de 4 sólo para u).
theorem modalSourcePart_derived (M : Model) (w0 : M.W) (u : M.D) (hN : NecNec M w0 u)
    (hW : ∀ v, M.R w0 v → M.CoreAxioms v ∧ UniqueNec M v ∧ DistDown M v) :
    ModalSourcePart M w0 u := by
  intro v hv Y hY hAll
  have hw := hW v hv
  cases hw.1.A2 (M.Cont v) hw.1.A1 (fun _ h => h) with
  | intro X0 hX0 =>
    cases (hw.1.A3 v X0 _ hX0).1 with
    | intro x hx =>
      have e : x = u := hw.2.1 x u (gm_nec M v hw.1 x ⟨X0, hX0, hx⟩) (hN v hv)
      rw [e] at hx
      exact ⟨X0, hw.2.2 X0 _ Y hX0 hY hAll, hx⟩

-- Costes.
theorem necNec_denial_cost (M : Model) (w0 : M.W) (u : M.D) (hN : M.NecEx w0 u)
    (h : ¬ NecNec M w0 u) : ∃ v, M.R w0 v ∧ M.Cont v u := by
  apply Classical.byContradiction
  intro hC
  apply h
  intro v hv
  exact ⟨hN.2 v hv, fun z hz => Classical.byContradiction fun hn => hC ⟨v, hv, hN.2 v hv, z, hz, hn⟩⟩

theorem absNec_denial_cost (M : Model) (u : M.D) (h : ¬ AbsNec M u) : ∃ w, M.Cont w u := by
  apply Classical.byContradiction
  intro hC
  apply h
  intro w v hwv hE
  exact Classical.byContradiction fun hn => hC ⟨w, hE, v, hwv, hn⟩

theorem unlimited_denial_cost (M : Model) (w0 : M.W) (u : M.D) (h : ¬ Unlimited M w0 u) :
    ∃ n v, Reach M n w0 v ∧ ¬ M.E v u := by
  apply Classical.byContradiction
  intro hC
  apply h
  intro n v hr
  exact Classical.byContradiction fun hn => hC ⟨n, v, hr, hn⟩

-- Infinitud de Aquino: no recibida en otro (no fundada), no material (no ST),
-- no limitada por ninguna otra cosa (no depende existencialmente de nada distinto).
def DependsOn (M : Model) (w0 : M.W) (u x : M.D) : Prop :=
  (M.E w0 u → M.E w0 x) ∧ ∀ v, M.R w0 v → M.E v u → M.E v x

-- 0 axiomas: un necesario sólo puede depender de necesarios (nada contingente lo limita).
theorem nec_depends_only_on_nec (M : Model) (w0 : M.W) (u x : M.D) (hN : M.NecEx w0 u)
    (hD : DependsOn M w0 u x) : M.NecEx w0 x :=
  ⟨hD.1 hN.1, fun v hv => hD.2 v hv (hN.2 v hv)⟩

def AquinasInfinite (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (u : M.D) : Prop :=
  M.NecEx w0 u ∧ (∀ Z, ¬ M.G w0 Z (fun y => y = u)) ∧ ¬ ST w0 u ∧
  ∀ x, x ≠ u → ¬ DependsOn M w0 u x

-- Teorema maestro: con las premisas del encierro (rama GDG+NoBrute), DistDown
-- y el principio de Clarke, el fundamento es Aquino-infinito, ilimitado
-- (Clarke), fuente única (fuente única) y necesariamente necesario.
theorem unlimited_soleSource_ground (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hA3 : M.AxA3) (hST : STPrem M w0 ST st) (hD : WeakPSR_Diag M w0)
    (hInh : GroundInheritance M w0) (hG : GDG M w0) (hNB : M.NoBruteNecessaryMultiplicity w0)
    (hDD : DistDown M w0) (hClarke : ∀ u, M.NecEx w0 u → AbsNec M u) :
    ∃ u, AquinasInfinite M w0 ST u ∧ Unlimited M w0 u ∧ SoleSource M w0 u ∧ NecNec M w0 u := by
  have ax : M.CoreAxioms w0 := ⟨⟨st, hST.2⟩, diag_PSR_to_A2 M w0 hInh hD, hA3⟩
  cases ground_profile M w0 ST st hA3 hST hD hInh hG hNB with
  | intro u hu =>
    have hUN : UniqueNec M w0 := fun x y hx hy => (hu.2.1 x hx).trans (hu.2.1 y hy).symm
    cases soleSource_derived M w0 ax (uniqueGM_of_uniqueNec M w0 ax hUN) hDD with
    | intro u' hu' =>
      have e : u' = u := hu.2.1 u' hu'.1
      rw [e] at hu'
      refine ⟨u, ⟨hu.1, hu.2.2.2.1, hu.2.2.2.2.1, fun x hx hDep => hx ?_⟩,
        unlimited_of_absNec M w0 u hu.1.1 (hClarke u hu.1), hu'.2,
        necNec_of_absNec M w0 u hu.1 (hClarke u hu.1)⟩
      exact hu.2.1 x (nec_depends_only_on_nec M w0 u x hu.1 hDep)

-- ============================================================
-- 64. MUTANTES de fuente única / infinitud
-- ============================================================
-- (a) sin A1
def MN1 : Model where
  W := W2
  R := fun _ _ => True
  D := Unit
  E := fun _ _ => False
  G := fun _ _ _ => False

theorem source_mut_noA1 :
    ¬ MN1.AxA1 .w0 ∧ MN1.AxA2 .w0 ∧ MN1.AxA3 ∧ UniqueGM MN1 .w0 ∧ DistDown MN1 .w0 ∧
    ¬ ∃ u, MN1.NecEx .w0 u ∧ SoleSource MN1 .w0 u := by
  refine ⟨fun h => ?_, fun Y hNE hAll => ?_, fun _ _ _ h => h.elim,
    fun x _ hx _ => ?_, fun _ _ _ h => h.elim, fun h => ?_⟩
  · cases h with | intro x hx => exact hx.1
  · cases hNE with | intro y hy => exact (hAll y hy).1.elim
  · cases hx with | intro X hX => exact hX.1.elim
  · cases h with | intro u hu => exact hu.1.1

-- (b) sin A2
def MN2 : Model where
  W := W2
  R := fun _ _ => True
  D := Unit
  E := fun w _ => w = .w0
  G := fun _ _ _ => False

theorem mn2_cont : MN2.Cont .w0 () := ⟨rfl, .w1, trivial, fun h => by cases h⟩

theorem source_mut_noA2 :
    MN2.AxA1 .w0 ∧ ¬ MN2.AxA2 .w0 ∧ MN2.AxA3 ∧ UniqueGM MN2 .w0 ∧ DistDown MN2 .w0 ∧
    ¬ ∃ u, MN2.NecEx .w0 u ∧ SoleSource MN2 .w0 u := by
  refine ⟨⟨(), mn2_cont⟩, fun h => ?_, fun _ _ _ h => h.elim,
    fun x _ hx _ => ?_, fun _ _ _ h => h.elim, fun h => ?_⟩
  · cases h (fun _ => True) ⟨(), trivial⟩ (fun y _ => by cases y; exact mn2_cont) with
    | intro X hX => exact hX
  · cases hx with | intro X hX => exact hX.1.elim
  · cases h with
    | intro u hu =>
      have e : (W2.w1 : MN2.W) = W2.w0 := hu.1.2 .w1 trivial
      cases e

-- (c) sin A3 (autofundamentación)
def MN3 : Model where
  W := W2
  R := fun _ _ => True
  D := Unit
  E := fun w _ => w = .w0
  G := fun _ X Y => ∀ d, X d ↔ Y d

theorem mn3_cont : MN3.Cont .w0 () := ⟨rfl, .w1, trivial, fun h => by cases h⟩

theorem source_mut_noA3 :
    MN3.AxA1 .w0 ∧ MN3.AxA2 .w0 ∧ ¬ MN3.AxA3 ∧ UniqueGM MN3 .w0 ∧ DistDown MN3 .w0 ∧
    ¬ ∃ u, MN3.NecEx .w0 u ∧ SoleSource MN3 .w0 u := by
  refine ⟨⟨(), mn3_cont⟩, fun Y _ _ => ⟨Y, fun _ => Iff.rfl⟩, fun h => ?_,
    fun x y _ _ => by cases x; cases y; rfl, fun X Y Y0 hG hNE hsub => ?_, fun h => ?_⟩
  · exact (h .w0 (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)).2.2.2 () trivial trivial
  · intro d
    cases d
    have hY0 : Y0 () := by
      cases hNE with
      | intro y hy => cases y; exact hy
    exact ⟨fun _ => hY0, fun h => (hG ()).mpr (hsub () h)⟩
  · cases h with
    | intro u hu =>
      have e : (W2.w1 : MN3.W) = W2.w0 := hu.1.2 .w1 trivial
      cases e

-- (d) sin DistDown: MO ({u} funda {a,b} y {b}; sólo {b} funda {a}).
def MO : Model where
  W := W3
  R := fun _ _ => True
  D := D3
  E := E3
  G := fun w X Y => w = .w0 ∧
    (((∀ x, X x ↔ x = .u) ∧ (∀ y, Y y ↔ (y = .a ∨ y = .b))) ∨
     ((∀ x, X x ↔ x = .u) ∧ (∀ y, Y y ↔ y = .b)) ∨
     ((∀ x, X x ↔ x = .b) ∧ (∀ y, Y y ↔ y = .a)))

theorem mo_cont (y : D3) : MO.Cont .w0 y ↔ (y = .a ∨ y = .b) := by
  constructor
  · intro h
    cases y with
    | u => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial
    | a => exact Or.inl rfl
    | b => exact Or.inr rfl
  · intro h
    cases h with
    | inl e => rw [e]; exact ⟨trivial, .w2, trivial, fun h => h⟩
    | inr e => rw [e]; exact ⟨trivial, .w1, trivial, fun h => h⟩

theorem mo_nec (z : D3) (h : MO.NecEx .w0 z) : z = .u := by
  cases z with
  | u => rfl
  | a => exact (h.2 .w2 trivial).elim
  | b => exact (h.2 .w1 trivial).elim

theorem mo_ground_a (X : D3 → Prop) (hG : MO.G .w0 X (fun y => y = .a)) :
    ∀ x, X x ↔ x = .b := by
  cases hG.2 with
  | inl g => have e := (g.2 .b).mpr (Or.inr rfl); cases e
  | inr g =>
    cases g with
    | inl g => have e := (g.2 .a).mp rfl; cases e
    | inr g => exact g.1

theorem mo_core : MO.CoreAxioms .w0 := by
  refine ⟨⟨.a, (mo_cont .a).mpr (Or.inl rfl)⟩, ?_, ?_⟩
  · intro Y hNE hAll
    have hsub : ∀ y, Y y → y = .a ∨ y = .b := fun y hy => (mo_cont y).mp (hAll y hy)
    cases Classical.em (Y .a) with
    | inl ha =>
      cases Classical.em (Y .b) with
      | inl hb =>
        refine ⟨fun x => x = .u, rfl, Or.inl ⟨fun _ => Iff.rfl, fun y => ⟨hsub y, fun h => ?_⟩⟩⟩
        cases h with
        | inl e => rw [e]; exact ha
        | inr e => rw [e]; exact hb
      | inr hb =>
        refine ⟨fun x => x = .b, rfl, Or.inr (Or.inr ⟨fun _ => Iff.rfl, fun y => ⟨fun hy => ?_, fun e => ?_⟩⟩)⟩
        · cases hsub y hy with
          | inl e => exact e
          | inr e => rw [e] at hy; exact absurd hy hb
        · rw [e]; exact ha
    | inr ha =>
      refine ⟨fun x => x = .u, rfl, Or.inr (Or.inl ⟨fun _ => Iff.rfl, fun y => ⟨fun hy => ?_, fun e => ?_⟩⟩)⟩
      · cases hsub y hy with
        | inl e => rw [e] at hy; exact absurd hy ha
        | inr e => exact e
      · cases hNE with
        | intro y0 h0 =>
          rw [e]
          cases hsub y0 h0 with
          | inl e0 => rw [e0] at h0; exact absurd h0 ha
          | inr e0 => rw [e0] at h0; exact h0
  · intro w X Y hG
    cases hG with
    | intro hw h =>
      cases hw
      have hJ : ∀ Z : D3 → Prop, MO.JointEx .w0 Z := fun _ x _ => by cases x <;> exact trivial
      cases h with
      | inl g =>
        refine ⟨⟨.u, (g.1 .u).mpr rfl⟩, hJ X, hJ Y, fun x hx hy => ?_⟩
        have e := (g.1 x).mp hx
        rw [e] at hy
        cases (g.2 .u).mp hy with
        | inl e => cases e
        | inr e => cases e
      | inr g =>
        cases g with
        | inl g =>
          refine ⟨⟨.u, (g.1 .u).mpr rfl⟩, hJ X, hJ Y, fun x hx hy => ?_⟩
          have e := (g.1 x).mp hx
          rw [e] at hy
          have e2 := (g.2 .u).mp hy
          cases e2
        | inr g =>
          refine ⟨⟨.b, (g.1 .b).mpr rfl⟩, hJ X, hJ Y, fun x hx hy => ?_⟩
          have e := (g.1 x).mp hx
          rw [e] at hy
          have e2 := (g.2 .b).mp hy
          cases e2

theorem mo_uniqueGM : UniqueGM MO .w0 := by
  have gm : ∀ z, GM MO .w0 z → z = .u := by
    intro z hz
    cases hz with
    | intro X hX =>
      cases hX.1.2 with
      | inl g => exact (g.1 z).mp hX.2
      | inr g =>
        cases g with
        | inl g => have e := (g.2 .a).mp ((mo_cont .a).mpr (Or.inl rfl)); cases e
        | inr g => have e := (g.2 .b).mp ((mo_cont .b).mpr (Or.inr rfl)); cases e
  intro x y hx hy
  exact (gm x hx).trans (gm y hy).symm

theorem source_mut_noDistDown :
    MO.CoreAxioms .w0 ∧ UniqueGM MO .w0 ∧ ¬ DistDown MO .w0 ∧ ¬ SourcePart MO .w0 .u ∧
    ¬ ∃ z, MO.NecEx .w0 z ∧ SoleSource MO .w0 z := by
  have hCa : ∀ y, y = D3.a → MO.Cont .w0 y := fun y e => by
    rw [e]; exact (mo_cont .a).mpr (Or.inl rfl)
  refine ⟨mo_core, mo_uniqueGM, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hG : MO.G .w0 (fun x => x = .u) (MO.Cont .w0) := ⟨rfl, Or.inl ⟨fun _ => Iff.rfl, mo_cont⟩⟩
    have h2 := h _ _ (fun y => y = .a) hG ⟨.a, rfl⟩ (fun y hy => hCa y hy)
    have e := (mo_ground_a _ h2 .u).mp rfl
    cases e
  · cases h (fun y => y = .a) ⟨.a, rfl⟩ hCa with
    | intro X hX =>
      have e := (mo_ground_a X hX.1 .u).mp hX.2
      cases e
  · cases h with
    | intro z hz =>
      have eu := mo_nec z hz.1
      cases hz.2 (fun y => y = .a) ⟨.a, rfl⟩ hCa with
      | intro X hX =>
        have e := (mo_ground_a X hX.1 z).mp ((hX.2 z).mpr rfl)
        rw [eu] at e
        cases e

-- (e) sin UniqueGM / UniqueNec: dos necesarios u1,u2 fundan conjuntamente.
def M2N : Model where
  W := W2
  R := fun _ _ => True
  D := DC
  E := EC
  G := fun w X Y => w = .w0 ∧ (∀ x, X x ↔ (x = .u1 ∨ x = .u2)) ∧ (∃ y, Y y) ∧ (∀ y, Y y → y = .a)

theorem m2n_cont (y : DC) : M2N.Cont .w0 y ↔ y = .a := by
  constructor
  · intro h
    cases y with
    | a => rfl
    | u1 => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial
    | u2 => exfalso; cases h.2 with | intro v hv => cases v <;> exact hv.2 trivial
  · intro e
    rw [e]
    exact ⟨trivial, .w1, trivial, fun h => h⟩

theorem m2n_core : M2N.CoreAxioms .w0 := by
  refine ⟨⟨.a, (m2n_cont .a).mpr rfl⟩, fun Y hNE hAll =>
    ⟨fun x => x = .u1 ∨ x = .u2, rfl, fun _ => Iff.rfl, hNE, fun y hy => (m2n_cont y).mp (hAll y hy)⟩, ?_⟩
  intro w X Y hG
  cases hG with
  | intro hw h =>
    cases hw
    refine ⟨⟨.u1, (h.1 .u1).mpr (Or.inl rfl)⟩, fun x _ => by cases x <;> exact trivial,
      fun x _ => by cases x <;> exact trivial, fun x hx hy => ?_⟩
    have e := h.2.2 x hy
    rw [e] at hx
    cases (h.1 .a).mp hx with
    | inl e => cases e
    | inr e => cases e

theorem m2n_gm (c : DC) (hc : c = .u1 ∨ c = .u2) : GM M2N .w0 c :=
  ⟨fun x => x = .u1 ∨ x = .u2,
    ⟨rfl, fun _ => Iff.rfl, ⟨.a, (m2n_cont .a).mpr rfl⟩, fun y hy => (m2n_cont y).mp hy⟩, hc⟩

theorem source_mut_noUniqueGM :
    M2N.CoreAxioms .w0 ∧ DistDown M2N .w0 ∧ ¬ UniqueGM M2N .w0 ∧ ¬ UniqueNec M2N .w0 ∧
    SourcePart M2N .w0 .u1 ∧ (¬ ∃ u, M2N.NecEx .w0 u ∧ SoleSource M2N .w0 u) ∧
    DependsOn M2N .w0 .u1 .u2 := by
  have hn : ∀ c : DC, c = .u1 ∨ c = .u2 → M2N.NecEx .w0 c := fun c hc => by
    cases hc with
    | inl e => rw [e]; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
    | inr e => rw [e]; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
  refine ⟨m2n_core, fun X Y Y0 hG hNE hsub => ⟨hG.1, hG.2.1, hNE, fun y hy => hG.2.2.2 y (hsub y hy)⟩,
    fun h => ?_, fun h => ?_, fun Y hNE hAll => ?_, fun h => ?_,
    ⟨fun _ => trivial, fun v _ _ => by cases v <;> exact trivial⟩⟩
  · have e := h .u1 .u2 (m2n_gm .u1 (Or.inl rfl)) (m2n_gm .u2 (Or.inr rfl))
    cases e
  · have e := h .u1 .u2 (hn .u1 (Or.inl rfl)) (hn .u2 (Or.inr rfl))
    cases e
  · exact ⟨_, ⟨rfl, fun _ => Iff.rfl, hNE, fun y hy => (m2n_cont y).mp (hAll y hy)⟩, Or.inl rfl⟩
  · cases h with
    | intro u hu =>
      cases hu.2 (fun y => y = .a) ⟨.a, rfl⟩ (fun y e => by rw [e]; exact (m2n_cont .a).mpr rfl) with
      | intro X hX =>
        have e1 := (hX.2 .u1).mp ((hX.1.2.1 .u1).mpr (Or.inl rfl))
        have e2 := (hX.2 .u2).mp ((hX.1.2.1 .u2).mpr (Or.inr rfl))
        rw [← e2] at e1
        cases e1

-- (f) marco NO transitivo: NecNec, AbsNec, ilimitación y fuente única modal
-- fallan aunque núcleo, UniqueNec y DistDown valgan en w0 y en el sucesor.
inductive WK where | k0 | kv | kz

def RK : WK → WK → Prop
  | .k0, .kv => True
  | .kv, .kz => True
  | _, _ => False

def EK : WK → D3 → Prop
  | .k0, .u => True | .k0, .a => True
  | .kv, .u => True | .kv, .b => True
  | .kz, .b => True
  | _, _ => False

def MK : Model where
  W := WK
  R := RK
  D := D3
  E := EK
  G := fun w X Y => (w = .k0 ∧ (∀ x, X x ↔ x = .u) ∧ (∀ y, Y y ↔ y = .a)) ∨
                    (w = .kv ∧ (∀ x, X x ↔ x = .b) ∧ (∀ y, Y y ↔ y = .u))

theorem mk_cont0 (y : D3) : MK.Cont .k0 y ↔ y = .a := by
  constructor
  · intro h
    cases h with
    | intro hE h2 =>
      cases h2 with
      | intro v hv =>
        cases y <;> cases v <;>
          first | rfl | exact (hv.1 : False).elim | exact (hv.2 trivial).elim | exact (hE : False).elim
  · intro e
    rw [e]
    exact ⟨trivial, .kv, trivial, fun h => h⟩

theorem mk_contv (y : D3) : MK.Cont .kv y ↔ y = .u := by
  constructor
  · intro h
    cases h with
    | intro hE h2 =>
      cases h2 with
      | intro v hv =>
        cases y <;> cases v <;>
          first | rfl | exact (hv.1 : False).elim | exact (hv.2 trivial).elim | exact (hE : False).elim
  · intro e
    rw [e]
    exact ⟨trivial, .kz, trivial, fun h => h⟩

theorem mk_A3 : MK.AxA3 := by
  intro w X Y hG
  cases hG with
  | inl g =>
    have hw := g.1
    subst hw
    refine ⟨⟨.u, (g.2.1 .u).mpr rfl⟩, fun x hx => ?_, fun y hy => ?_, fun x hx hy => ?_⟩
    · rw [(g.2.1 x).mp hx]; exact trivial
    · rw [(g.2.2 y).mp hy]; exact trivial
    · have e1 := (g.2.1 x).mp hx
      have e2 := (g.2.2 x).mp hy
      rw [e1] at e2
      cases e2
  | inr g =>
    have hw := g.1
    subst hw
    refine ⟨⟨.b, (g.2.1 .b).mpr rfl⟩, fun x hx => ?_, fun y hy => ?_, fun x hx hy => ?_⟩
    · rw [(g.2.1 x).mp hx]; exact trivial
    · rw [(g.2.2 y).mp hy]; exact trivial
    · have e1 := (g.2.1 x).mp hx
      have e2 := (g.2.2 x).mp hy
      rw [e1] at e2
      cases e2

theorem mk_core0 : MK.CoreAxioms .k0 := by
  refine ⟨⟨.a, (mk_cont0 .a).mpr rfl⟩, fun Y hNE hAll => ?_, mk_A3⟩
  refine ⟨fun x => x = .u, Or.inl ⟨rfl, fun _ => Iff.rfl, fun y => ⟨fun hy => (mk_cont0 y).mp (hAll y hy), fun e => ?_⟩⟩⟩
  cases hNE with
  | intro y0 h0 =>
    have e0 := (mk_cont0 y0).mp (hAll y0 h0)
    rw [e0] at h0
    rw [e]
    exact h0

theorem mk_corev : MK.CoreAxioms .kv := by
  refine ⟨⟨.u, (mk_contv .u).mpr rfl⟩, fun Y hNE hAll => ?_, mk_A3⟩
  refine ⟨fun x => x = .b, Or.inr ⟨rfl, fun _ => Iff.rfl, fun y => ⟨fun hy => (mk_contv y).mp (hAll y hy), fun e => ?_⟩⟩⟩
  cases hNE with
  | intro y0 h0 =>
    have e0 := (mk_contv y0).mp (hAll y0 h0)
    rw [e0] at h0
    rw [e]
    exact h0

theorem mk_uniqueNec0 : UniqueNec MK .k0 := by
  have h : ∀ x, MK.NecEx .k0 x → x = .u := fun x hx => by
    cases x with
    | u => rfl
    | a => exact (hx.2 .kv trivial : False).elim
    | b => exact (hx.1 : False).elim
  intro x y hx hy
  exact (h x hx).trans (h y hy).symm

theorem mk_uniqueNecv : UniqueNec MK .kv := by
  have h : ∀ x, MK.NecEx .kv x → x = .b := fun x hx => by
    cases x with
    | u => exact (hx.2 .kz trivial : False).elim
    | a => exact (hx.1 : False).elim
    | b => rfl
  intro x y hx hy
  exact (h x hx).trans (h y hy).symm

theorem mk_distDown0 : DistDown MK .k0 := by
  intro X Y Y0 hG hNE hsub
  cases hG with
  | inl g =>
    refine Or.inl ⟨g.1, g.2.1, fun y => ⟨fun hy => (g.2.2 y).mp (hsub y hy), fun e => ?_⟩⟩
    cases hNE with
    | intro y0 h0 =>
      have e0 := (g.2.2 y0).mp (hsub y0 h0)
      rw [e0] at h0
      rw [e]
      exact h0
  | inr g => have e := g.1; cases e

theorem mk_distDownv : DistDown MK .kv := by
  intro X Y Y0 hG hNE hsub
  cases hG with
  | inl g => have e := g.1; cases e
  | inr g =>
    refine Or.inr ⟨g.1, g.2.1, fun y => ⟨fun hy => (g.2.2 y).mp (hsub y hy), fun e => ?_⟩⟩
    cases hNE with
    | intro y0 h0 =>
      have e0 := (g.2.2 y0).mp (hsub y0 h0)
      rw [e0] at h0
      rw [e]
      exact h0

theorem mk_nec_u : MK.NecEx .k0 .u :=
  ⟨trivial, fun v hv => by cases v <;> first | exact trivial | exact (hv : False).elim⟩

theorem modal_mut_noTrans :
    MK.CoreAxioms .k0 ∧ MK.CoreAxioms .kv ∧ UniqueNec MK .k0 ∧ UniqueNec MK .kv ∧
    DistDown MK .k0 ∧ DistDown MK .kv ∧ MK.NecEx .k0 .u ∧ SoleSource MK .k0 .u ∧
    ¬ TransR MK ∧ ¬ NecNec MK .k0 .u ∧ ¬ AbsNec MK .u ∧ ¬ Unlimited MK .k0 .u ∧
    ¬ ModalSourcePart MK .k0 .u := by
  refine ⟨mk_core0, mk_corev, mk_uniqueNec0, mk_uniqueNecv, mk_distDown0, mk_distDownv,
    mk_nec_u, fun Y hNE hAll => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine ⟨fun x => x = .u, Or.inl ⟨rfl, fun _ => Iff.rfl, fun y => ⟨fun hy => (mk_cont0 y).mp (hAll y hy), fun e => ?_⟩⟩, fun _ => Iff.rfl⟩
    cases hNE with
    | intro y0 h0 =>
      have e0 := (mk_cont0 y0).mp (hAll y0 h0)
      rw [e0] at h0
      rw [e]
      exact h0
  · exact (h .k0 .kv .kz trivial trivial : False)
  · exact ((h .kv trivial).2 .kz trivial : False)
  · exact (h .kv .kz trivial trivial : False)
  · exact (h 2 .kz ⟨.kv, trivial, .kz, trivial, rfl⟩ : False)
  · cases h .kv trivial (fun y => y = .u) ⟨.u, rfl⟩
        (fun y e => by rw [e]; exact (mk_contv .u).mpr rfl) with
    | intro X hX =>
      cases hX.1 with
      | inl g => have e := g.1; cases e
      | inr g => have e := (g.2.1 .u).mp hX.2; cases e

-- Tabla de mutantes de la fuente única (fuente única) y de la parte modal/Clarke.
theorem source_mutant_table :
    (¬ MN1.AxA1 .w0 ∧ ¬ ∃ u, MN1.NecEx .w0 u ∧ SoleSource MN1 .w0 u) ∧
    (¬ MN2.AxA2 .w0 ∧ ¬ ∃ u, MN2.NecEx .w0 u ∧ SoleSource MN2 .w0 u) ∧
    (¬ MN3.AxA3 ∧ ¬ ∃ u, MN3.NecEx .w0 u ∧ SoleSource MN3 .w0 u) ∧
    (¬ UniqueGM M2N .w0 ∧ ¬ ∃ u, M2N.NecEx .w0 u ∧ SoleSource M2N .w0 u) ∧
    (¬ DistDown MO .w0 ∧ ¬ ∃ z, MO.NecEx .w0 z ∧ SoleSource MO .w0 z) ∧
    (¬ TransR MK ∧ ¬ AbsNec MK .u ∧ ¬ Unlimited MK .k0 .u ∧ ¬ ModalSourcePart MK .k0 .u) :=
  ⟨⟨source_mut_noA1.1, source_mut_noA1.2.2.2.2.2⟩, ⟨source_mut_noA2.2.1, source_mut_noA2.2.2.2.2.2⟩,
   ⟨source_mut_noA3.2.2.1, source_mut_noA3.2.2.2.2.2⟩,
   ⟨source_mut_noUniqueGM.2.2.1, source_mut_noUniqueGM.2.2.2.2.2.1⟩,
   ⟨source_mut_noDistDown.2.2.1, source_mut_noDistDown.2.2.2.2⟩,
   ⟨modal_mut_noTrans.2.2.2.2.2.2.2.2.1, modal_mut_noTrans.2.2.2.2.2.2.2.2.2.2.1,
    modal_mut_noTrans.2.2.2.2.2.2.2.2.2.2.2.1, modal_mut_noTrans.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

-- ============================================================
-- 65. INVARIANCIA (p-morfismos) de fuente única e infinitud
-- ============================================================
theorem pmor_sourcePart {M N : Model} (p : PMor M N) (w0 : M.W) (u : M.D) :
    SourcePart M w0 u ↔ SourcePart N (p.fW w0) (p.fD u) := by
  constructor
  · intro h Y' hNE hAll
    have hNE' : ∃ x, Y' (p.fD x) := by
      cases hNE with
      | intro y hy => exact ⟨p.gD y, by rw [p.fg]; exact hy⟩
    cases h (fun x => Y' (p.fD x)) hNE' (fun x hx => (p.cont w0 x).mpr (hAll _ hx)) with
    | intro X hX =>
      have hG : N.G (p.fW w0) (fun y => X (p.gD y)) (fun y => Y' (p.fD (p.gD y))) :=
        (p.hG w0 X _).mp hX.1
      have eY : (fun y => Y' (p.fD (p.gD y))) = Y' := funext fun y => by rw [p.fg]
      rw [eY] at hG
      exact ⟨_, hG, show X (p.gD (p.fD u)) by rw [p.gf]; exact hX.2⟩
  · intro h Y hNE hAll
    have hNE' : ∃ y, Y (p.gD y) := by
      cases hNE with
      | intro x hx => exact ⟨p.fD x, by rw [p.gf]; exact hx⟩
    cases h (fun y => Y (p.gD y)) hNE' (fun y hy => (p.cont' w0 y).mpr (hAll _ hy)) with
    | intro X' hX' =>
      have hG : M.G w0 (fun x => X' (p.fD x)) (fun x => Y (p.gD (p.fD x))) :=
        (p.G' w0 X' _).mp hX'.1
      have eY : (fun x => Y (p.gD (p.fD x))) = Y := funext fun x => by rw [p.gf]
      rw [eY] at hG
      exact ⟨_, hG, hX'.2⟩

theorem pmor_reach_forth {M N : Model} (p : PMor M N) :
    ∀ n w v, Reach M n w v → Reach N n (p.fW w) (p.fW v) := by
  intro n
  induction n with
  | zero =>
    intro w v h
    have e : w = v := h
    rw [e]
    exact rfl
  | succ n ih =>
    intro w v h
    cases h with
    | intro z hz => exact ⟨p.fW z, p.forth w z hz.1, ih z v hz.2⟩

theorem pmor_reach_back {M N : Model} (p : PMor M N) :
    ∀ n w v', Reach N n (p.fW w) v' → ∃ v, Reach M n w v ∧ p.fW v = v' := by
  intro n
  induction n with
  | zero =>
    intro w v' h
    exact ⟨w, rfl, h⟩
  | succ n ih =>
    intro w v' h
    cases h with
    | intro z' hz' =>
      cases p.back w z' hz'.1 with
      | intro z hz =>
        have hr := hz'.2
        rw [← hz.2] at hr
        cases ih z v' hr with
        | intro v hv => exact ⟨v, ⟨z, hz.1, hv.1⟩, hv.2⟩

theorem pmor_unlimited {M N : Model} (p : PMor M N) (w0 : M.W) (u : M.D) :
    Unlimited M w0 u ↔ Unlimited N (p.fW w0) (p.fD u) := by
  constructor
  · intro h n v' hr
    cases pmor_reach_back p n w0 v' hr with
    | intro v hv =>
      rw [← hv.2]
      exact (p.hE v u).mp (h n v hv.1)
  · intro h n v hr
    exact (p.hE v u).mpr (h n (p.fW v) (pmor_reach_forth p n w0 v hr))

-- ============================================================
-- 66. TABLA `#print axioms` v3.7 (Lean 4.36.0, teoremas de §55–§65)
-- ============================================================
--   composed_coupled                         CONSTRUCTIVO (0 axiomas)
--   coupled_fixes                            CONSTRUCTIVO (0 axiomas)
--   fixes_iff_cont                           CONSTRUCTIVO (0 axiomas)
--   hume_dictum_cont                         CONSTRUCTIVO (0 axiomas)
--   natPrinciple_cont                        CONSTRUCTIVO (0 axiomas)
--   stprem_from_naturalism                   CONSTRUCTIVO (0 axiomas)
--   necessary_state_thin                     CONSTRUCTIVO (0 axiomas)
--   oppy_price                               CONSTRUCTIVO (0 axiomas)
--   oppy_thin_model                          CONSTRUCTIVO (0 axiomas)
--   m3_cont_a                                CONSTRUCTIVO (0 axiomas)
--   naturalism_consistent_with_ground        CONSTRUCTIVO (0 axiomas)
--   cycLeft_refl                             [propext] (no clásico)
--   bulbs_loop_inconsistent                  [propext] (no clásico)
--   causal_loop_excluded                     [propext] (no clásico)
--   lastFire_lawful                          CONSTRUCTIVO (0 axiomas)
--   fr_lawful                                CONSTRUCTIVO (0 axiomas)
--   fr_locally_grim                          [propext] (no clásico)
--   fr_restricted                            CONSTRUCTIVO (0 axiomas)
--   allGrim_not_WF                           CONSTRUCTIVO (0 axiomas)
--   dana_schmid_dilemma                      [propext] (no clásico)
--   koons_patch_no_inf_past                  CONSTRUCTIVO (0 axiomas)
--   della_rocca_no_distinctions              CONSTRUCTIVO (0 axiomas)
--   della_rocca_vs_core                      CLÁSICO (propext, Classical.choice, Quot.sound)
--   fstar_psr_restricted_escape              CONSTRUCTIVO (0 axiomas)
--   pmor_transfer_ground                     CLÁSICO (propext, Classical.choice, Quot.sound)
--   agency_from_dichotomy                    CLÁSICO (propext, Classical.choice, Quot.sound)
--   m3_stprem_a                              CONSTRUCTIVO (0 axiomas)
--   agency_needs_chance_premise              CONSTRUCTIVO (0 axiomas)
--   agency_needs_dichotomy                   CLÁSICO (propext, Classical.choice, Quot.sound)
--   oppy_satisfies_agency_premises           CONSTRUCTIVO (0 axiomas)
--   uc35_to_37                               CONSTRUCTIVO (0 axiomas)
--   encierro_v37                             CLÁSICO (propext, Classical.choice, Quot.sound)
--   encierro_v37_naturalist                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   encierro_v37_disjunctive                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   mc_not_cut                               [propext] (no clásico)
--   mutant_kill_table_v37                    [propext] (no clásico)
--   source_over_all_impossible                 CONSTRUCTIVO (0 axiomas)
--   source_plural_constructive                 CONSTRUCTIVO (0 axiomas)
--   sourcePart_constructive                    CONSTRUCTIVO (0 axiomas)
--   soleSource_derived                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   uniqueGM_of_uniqueNec                    CLÁSICO (propext, Classical.choice, Quot.sound)
--   uniqueNec_of_noBrute                     CLÁSICO (propext, Classical.choice, Quot.sound)
--   sourcePart_denial_cost                         CLÁSICO (propext, Classical.choice, Quot.sound)
--   reach_absNec                             CONSTRUCTIVO (0 axiomas)
--   unlimited_of_absNec                      CONSTRUCTIVO (0 axiomas)
--   reach_succ_trans                         CONSTRUCTIVO (0 axiomas)
--   unlimited_of_trans                       CONSTRUCTIVO (0 axiomas)
--   necNec_of_absNec                         CONSTRUCTIVO (0 axiomas)
--   necNec_of_trans                          CONSTRUCTIVO (0 axiomas)
--   modalSourcePart_derived                        CLÁSICO (propext, Classical.choice, Quot.sound)
--   necNec_denial_cost                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   absNec_denial_cost                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   unlimited_denial_cost                    CLÁSICO (propext, Classical.choice, Quot.sound)
--   nec_depends_only_on_nec                  CONSTRUCTIVO (0 axiomas)
--   unlimited_soleSource_ground              CLÁSICO (propext, Classical.choice, Quot.sound)
--   source_mut_noA1                            CONSTRUCTIVO (0 axiomas)
--   mn2_cont                                 CONSTRUCTIVO (0 axiomas)
--   source_mut_noA2                            CONSTRUCTIVO (0 axiomas)
--   mn3_cont                                 CONSTRUCTIVO (0 axiomas)
--   source_mut_noA3                            CONSTRUCTIVO (0 axiomas)
--   mo_cont                                  CONSTRUCTIVO (0 axiomas)
--   mo_nec                                   CONSTRUCTIVO (0 axiomas)
--   mo_ground_a                              CONSTRUCTIVO (0 axiomas)
--   mo_core                                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   mo_uniqueGM                              CONSTRUCTIVO (0 axiomas)
--   source_mut_noDistDown                      CLÁSICO (propext, Classical.choice, Quot.sound)
--   m2n_cont                                 [propext] (no clásico)
--   m2n_core                                 [propext] (no clásico)
--   m2n_gm                                   [propext] (no clásico)
--   source_mut_noUniqueGM                      [propext] (no clásico)
--   mk_cont0                                 [propext] (no clásico)
--   mk_contv                                 [propext] (no clásico)
--   mk_A3                                    [propext] (no clásico)
--   mk_core0                                 [propext] (no clásico)
--   mk_corev                                 [propext] (no clásico)
--   mk_uniqueNec0                            [propext] (no clásico)
--   mk_uniqueNecv                            [propext] (no clásico)
--   mk_distDown0                             [propext] (no clásico)
--   mk_distDownv                             [propext] (no clásico)
--   mk_nec_u                                 [propext] (no clásico)
--   modal_mut_noTrans                        [propext] (no clásico)
--   source_mutant_table                        CLÁSICO (propext, Classical.choice, Quot.sound)
--   pmor_sourcePart                            [Quot.sound] (no clásico)
--   pmor_reach_forth                         CONSTRUCTIVO (0 axiomas)
--   pmor_reach_back                          CONSTRUCTIVO (0 axiomas)
--   pmor_unlimited                           CONSTRUCTIVO (0 axiomas)
--   PMor.E'                                  CONSTRUCTIVO (0 axiomas)
--   PMor.cont                                CONSTRUCTIVO (0 axiomas)
--   PMor.cont'                               CONSTRUCTIVO (0 axiomas)
--   PMor.nec                                 CONSTRUCTIVO (0 axiomas)
--   PMor.G'                                  [Quot.sound] (no clásico)
--   PMor.core_iff                            [Quot.sound] (no clásico)
-- Ningún axioma propio; ningún sorry. Las filas CLÁSICO heredan de theorem1b/2a/2c,
-- gm_nec o usan byContradiction (formas de coste/disyuntivas).

-- ============================================================
-- 67. v3.8 — CONJUNTO PRIMITIVO MÍNIMO
-- ============================================================
-- Auditoría (premisas usadas por encierro_v37 + §62–§63):
--  * WeakPSR_Diag + GroundInheritance  ⟶ FUSIONADAS en P2 = A2 (PSR de
--    fundamentación para pluralidades contingentes): dado A3 son equivalentes
--    (`diag_PSR_to_A2`, `diag_of_A2`, `inheritance_of_A2`).
--  * A1 ⟶ ELIMINADA (sale de STPrem).
--  * UncausedClause37 ⟶ rama GDG + NoBrute (P4, P5); UniqueGM / UniqueNec
--    DERIVADAS (`uniqueNec_of_noBrute`).
--  * DistDown ⟶ DEBILITADA a DistDownCont (sólo partes de Cont): P6.
--    Es exactamente equivalente a la fuente única del fundamento único
--    (`distDownCont_iff_soleSource`).
--  * Clarke (AbsNec global) y TransR ⟶ DEBILITADAS a ClarkeR (estabilidad de lo
--    necesario a lo largo del espacio alcanzable desde w0): P7. Equivale
--    exactamente a la ilimitación (`stableFrom_iff_unlimited`).
--  * Dichotomy, ChanceNeedsST: P8, P9 (sin cambio).
def DistDownCont (M : Model) (w0 : M.W) : Prop :=
  ∀ (X Y0 : M.D → Prop), M.G w0 X (M.Cont w0) → (∃ y, Y0 y) →
    (∀ y, Y0 y → M.Cont w0 y) → M.G w0 X Y0

theorem distDownCont_of_distDown (M : Model) (w0 : M.W) (h : DistDown M w0) :
    DistDownCont M w0 :=
  fun X Y0 hG hNE hAll => h X _ Y0 hG hNE hAll

def StableFrom (M : Model) (w0 : M.W) (u : M.D) : Prop :=
  ∀ n w v, Reach M n w0 w → M.R w v → M.E w u → M.E v u

def ClarkeR (M : Model) (w0 : M.W) : Prop := ∀ u, M.NecEx w0 u → StableFrom M w0 u
def ClarkeRC (M : Model) (w0 : M.W) : Prop :=
  ∀ u, M.NecExConstructive w0 u → StableFrom M w0 u
def UniqueNecC (M : Model) (w0 : M.W) : Prop :=
  ∀ x y, M.NecExConstructive w0 x → M.NecExConstructive w0 y → x = y

theorem reach_snoc (M : Model) :
    ∀ (n : Nat) (a b c : M.W), Reach M n a b → M.R b c → Reach M (n + 1) a c := by
  intro n
  induction n with
  | zero =>
    intro a b c h hbc
    have e : a = b := h
    rw [e]
    exact ⟨c, hbc, rfl⟩
  | succ n ih =>
    intro a b c h hbc
    cases h with
    | intro z hz => exact ⟨z, hz.1, ih z b c hz.2 hbc⟩

theorem reach_unsnoc (M : Model) :
    ∀ (n : Nat) (a c : M.W), Reach M (n + 1) a c → ∃ b, Reach M n a b ∧ M.R b c := by
  intro n
  induction n with
  | zero =>
    intro a c h
    cases h with
    | intro z hz =>
      have e : z = c := hz.2
      rw [← e]
      exact ⟨a, rfl, hz.1⟩
  | succ n ih =>
    intro a c h
    cases h with
    | intro z hz =>
      cases ih z c hz.2 with
      | intro b hb => exact ⟨b, ⟨z, hz.1, hb.1⟩, hb.2⟩

-- P7 es EXACTAMENTE la ilimitación (0 axiomas): no se puede pedir menos.
theorem stableFrom_iff_unlimited (M : Model) (w0 : M.W) (u : M.D) (hE : M.E w0 u) :
    StableFrom M w0 u ↔ Unlimited M w0 u := by
  constructor
  · intro hS n
    induction n with
    | zero =>
      intro v h
      have e : w0 = v := h
      rw [← e]
      exact hE
    | succ n ih =>
      intro v h
      cases reach_unsnoc M n w0 v h with
      | intro b hb => exact hS n b v hb.1 hb.2 (ih b hb.1)
  · intro hU n w v hr hwv _
    exact hU (n + 1) v (reach_snoc M n w0 w v hr hwv)

theorem necEx_of_stable (M : Model) (w0 : M.W) (u : M.D) (hE : M.E w0 u)
    (hS : StableFrom M w0 u) : M.NecEx w0 u :=
  ⟨hE, fun v hv => hS 0 w0 v rfl hv hE⟩

theorem necNec_of_stable (M : Model) (w0 : M.W) (u : M.D) (hE : M.E w0 u)
    (hS : StableFrom M w0 u) : NecNec M w0 u :=
  fun v hv => ⟨hS 0 w0 v rfl hv hE,
    fun z hz => hS 1 v z ⟨v, hv, rfl⟩ hz (hS 0 w0 v rfl hv hE)⟩

-- ClarkeR es más débil que Clarke global y que la transitividad.
theorem clarkeR_of_absNec (M : Model) (w0 : M.W) (h : ∀ u, M.NecEx w0 u → AbsNec M u) :
    ClarkeR M w0 :=
  fun u hN _ w v _ hwv hE => h u hN w v hwv hE

theorem clarkeR_of_trans (M : Model) (w0 : M.W) (hT : TransR M) : ClarkeR M w0 :=
  fun u hN n w v hr hwv hE =>
    (stableFrom_iff_unlimited M w0 u hN.1).mpr (unlimited_of_trans M w0 u hN hT) n w v hr hwv hE

theorem necEx_of_C (M : Model) (w0 : M.W) (u : M.D) (h : M.NecExConstructive w0 u) :
    M.NecEx w0 u :=
  ⟨h.1, fun v hv => Classical.byContradiction (h.2 v hv)⟩

theorem necExC_of_necEx (M : Model) (w0 : M.W) (u : M.D) (h : M.NecEx w0 u) :
    M.NecExConstructive w0 u :=
  ⟨h.1, fun v hv hn => hn (h.2 v hv)⟩

-- Los nueve principios primitivos.
structure Primitives (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) : Prop where
  p1 : M.AxA3
  p2 : M.AxA2 w0
  p3 : STPrem M w0 ST st
  p4 : GDG M w0
  p5 : M.NoBruteNecessaryMultiplicity w0
  p6 : DistDownCont M w0
  p7 : ClarkeR M w0
  p8 : Dichotomy M w0 Chancy Agential
  p9 : ChanceNeedsST M w0 ST Chancy

-- Forma constructiva (clásicamente equivalente, `primitivesC_of_primitives`).
structure PrimitivesC (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) : Prop where
  p1 : M.AxA3
  p2 : M.AxA2 w0
  p3 : STPrem M w0 ST st
  p4 : GDG M w0
  p5 : UniqueNecC M w0
  p6 : DistDownCont M w0
  p7 : ClarkeRC M w0
  p8 : Dichotomy M w0 Chancy Agential
  p9 : ChanceNeedsST M w0 ST Chancy

theorem primitivesC_of_primitives (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (P : Primitives M w0 ST st Chancy Agential) :
    PrimitivesC M w0 ST st Chancy Agential := by
  have ax : M.CoreAxioms w0 := ⟨⟨st, P.p3.2⟩, P.p2, P.p1⟩
  have hUN := uniqueNec_of_noBrute M w0 ax (noCGN_of_GDG M w0 P.p1 P.p4) P.p5
  exact ⟨P.p1, P.p2, P.p3, P.p4,
    fun x y hx hy => hUN x y (necEx_of_C M w0 x hx) (necEx_of_C M w0 y hy), P.p6,
    fun u hu => P.p7 u (necEx_of_C M w0 u hu), P.p8, P.p9⟩

-- ============================================================
-- 68. TEOREMA DEL PRIMER FUNDAMENTO
-- ============================================================
-- Perfil completo (sin nombres teológicos).
def FirstGround (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy Agential : (M.D → Prop) → Prop) (u : M.D) : Prop :=
  M.NecEx w0 u ∧ NecNec M w0 u ∧ Unlimited M w0 u ∧
  (∀ Z, ¬ M.G w0 Z (fun y => y = u)) ∧ ¬ ST w0 u ∧
  (∀ X, M.G w0 X (M.Cont w0) → ∀ x, X x ↔ x = u) ∧
  SoleSource M w0 u ∧
  (∀ x, x ≠ u → ¬ DependsOn M w0 u x) ∧
  ¬ M.NecessitatingGrounding w0 ∧
  ∃ X, M.IndeterministicPower w0 X (M.Cont w0) ∧ (∀ x, X x ↔ x = u) ∧
    Agential X ∧ ¬ Chancy X

-- Versión constructiva: 0 axiomas (comprobar en la tabla §72).
theorem first_ground_theorem_dn (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (P : PrimitivesC M w0 ST st Chancy Agential) :
    ∃ u, FirstGround M w0 ST Chancy Agential u ∧
      ∀ v, FirstGround M w0 ST Chancy Agential v → v = u := by
  have ax : M.CoreAxioms w0 := ⟨⟨st, P.p3.2⟩, P.p2, P.p1⟩
  have hSC := st_implies_cont_derived M w0 ST st P.p3.1 P.p3.2
  cases Model.theorem1a_constructive_ground M w0 ax with
  | intro X0 h0 =>
    cases h0.2.1 with
    | intro u hu =>
      have hEu : M.E w0 u := (h0.2.2.1 u hu).1
      have hS : StableFrom M w0 u := P.p7 u (h0.2.2.1 u hu)
      have hN : M.NecEx w0 u := necEx_of_stable M w0 u hEu hS
      have hUq : ∀ x, M.NecExConstructive w0 x → x = u :=
        fun x hx => P.p5 x u hx (h0.2.2.1 u hu)
      have hGC : ∀ X, M.G w0 X (M.Cont w0) → ∀ x, X x → M.NecExConstructive w0 x :=
        fun X hX x hx =>
          ⟨(P.p1 w0 X _ hX).2.1 x hx,
           fun v hv hn => (P.p1 w0 X _ hX).2.2.2 x hx ⟨(P.p1 w0 X _ hX).2.1 x hx, v, hv, hn⟩⟩
      have hSole : ∀ X, M.G w0 X (M.Cont w0) → ∀ x, X x ↔ x = u := by
        intro X hX x
        constructor
        · intro h
          exact hUq x (hGC X hX x h)
        · intro e
          cases (P.p1 w0 X _ hX).1 with
          | intro z hz =>
            have ez : z = u := hUq z (hGC X hX z hz)
            rw [e, ← ez]
            exact hz
      have hX0 := hSole X0 h0.1
      have hnST : ¬ ST w0 u := fun hs => necEx_not_cont M w0 u hN (hSC u hs)
      have hUnc : ∀ Z, ¬ M.G w0 Z (fun y => y = u) := by
        intro Z hZ
        have h3 := P.p1 w0 Z _ hZ
        cases h3.1 with
        | intro z hz =>
          have hNz : M.NecExConstructive w0 z :=
            ⟨h3.2.1 z hz, fun v hv hn => hn (P.p4 Z _ hZ v hv
              (fun y hy => by rw [hy]; exact hN.2 v hv) z hz)⟩
          exact h3.2.2.2 z hz (hUq z hNz)
      cases ax.A1 with
      | intro a ha =>
        cases ha.2 with
        | intro v hv =>
          have hJX0 : M.JointEx v X0 := fun x hx => by
            rw [(hX0 x).mp hx]
            exact hN.2 v hv.1
          have hIP : M.IndeterministicPower w0 X0 (M.Cont w0) :=
            ⟨h0.1, v, hv.1, hJX0, fun hJ => hv.2 (hJ a ha)⟩
          have hnCh : ¬ Chancy X0 := fun hc => by
            cases P.p9 X0 hc with
            | intro x hx =>
              have e : x = u := (hX0 x).mp hx.1
              rw [e] at hx
              exact hnST hx.2
          have hAg : Agential X0 := by
            cases P.p8 X0 hIP with
            | inl h => exact absurd h hnCh
            | inr h => exact h
          refine ⟨u, ⟨hN, necNec_of_stable M w0 u hEu hS,
            (stableFrom_iff_unlimited M w0 u hEu).mp hS, hUnc, hnST, hSole,
            fun Y hY hAll => ⟨X0, P.p6 X0 Y h0.1 hY hAll, hX0⟩,
            fun x hx hD => hx (hUq x (necExC_of_necEx M w0 x (nec_depends_only_on_nec M w0 u x hN hD))),
            fun hNG => hv.2 (hNG X0 _ h0.1 v hv.1 hJX0 a ha),
            X0, hIP, hX0, hAg, hnCh⟩, ?_⟩
          intro w hw
          exact hUq w (necExC_of_necEx M w0 w hw.1)

-- Teorema maestro (clásico sólo en el puente de formas equivalentes).
theorem first_ground_theorem (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (P : Primitives M w0 ST st Chancy Agential) :
    ∃ u, FirstGround M w0 ST Chancy Agential u ∧
      ∀ v, FirstGround M w0 ST Chancy Agential v → v = u :=
  first_ground_theorem_dn M w0 ST st Chancy Agential
    (primitivesC_of_primitives M w0 ST st Chancy Agential P)

-- Variante con las premisas de v3.7 (Diag + Herencia, DistDown, Clarke global o transitividad).
theorem first_ground_theorem_v37 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop)
    (hA3 : M.AxA3) (hST : STPrem M w0 ST st) (hD : WeakPSR_Diag M w0)
    (hInh : GroundInheritance M w0) (hG : GDG M w0) (hNB : M.NoBruteNecessaryMultiplicity w0)
    (hDD : DistDown M w0) (hCl : (∀ u, M.NecEx w0 u → AbsNec M u) ∨ TransR M)
    (hDic : Dichotomy M w0 Chancy Agential) (hCh : ChanceNeedsST M w0 ST Chancy) :
    ∃ u, FirstGround M w0 ST Chancy Agential u ∧
      ∀ v, FirstGround M w0 ST Chancy Agential v → v = u :=
  first_ground_theorem M w0 ST st Chancy Agential
    ⟨hA3, diag_PSR_to_A2 M w0 hInh hD, hST, hG, hNB, distDownCont_of_distDown M w0 hDD,
     match hCl with
     | Or.inl h => clarkeR_of_absNec M w0 h
     | Or.inr h => clarkeR_of_trans M w0 h, hDic, hCh⟩

-- Variante naturalista: STPrem sustituida por principios que acepta el naturalista.
theorem first_ground_theorem_naturalist (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop)
    (hA3 : M.AxA3) (hA2 : M.AxA2 w0) (hDep : STDependsOn M w0 ST st) (hE : M.E w0 st)
    (hNat : NatPrinciple M w0 st) (hG : GDG M w0) (hNB : M.NoBruteNecessaryMultiplicity w0)
    (hDD : DistDownCont M w0) (hCl : ClarkeR M w0)
    (hDic : Dichotomy M w0 Chancy Agential) (hCh : ChanceNeedsST M w0 ST Chancy) :
    ∃ u, FirstGround M w0 ST Chancy Agential u ∧
      ∀ v, FirstGround M w0 ST Chancy Agential v → v = u :=
  first_ground_theorem M w0 ST st Chancy Agential
    ⟨hA3, hA2, stprem_from_naturalism M w0 ST st hDep hE hNat, hG, hNB, hDD, hCl, hDic, hCh⟩

-- P6 es EXACTAMENTE la fuente única del fundamento único (no se puede pedir menos).
theorem distDownCont_iff_soleSource (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) (u : M.D)
    (hSole : ∀ X, M.G w0 X (M.Cont w0) → ∀ x, X x ↔ x = u) :
    DistDownCont M w0 ↔ SoleSource M w0 u := by
  constructor
  · intro hDD Y hY hAll
    cases ax.A2 (M.Cont w0) ax.A1 (fun _ h => h) with
    | intro X0 hX0 => exact ⟨X0, hDD X0 Y hX0 hY hAll, hSole X0 hX0⟩
  · intro hO X Y0 hX hNE hAll
    cases hO Y0 hNE hAll with
    | intro X' hX' =>
      have e : X' = X := funext fun x => propext ((hX'.2 x).trans (hSole X hX x).symm)
      rw [← e]
      exact hX'.1

-- ============================================================
-- 69. PRECIOS DE NEGACIÓN de cada primitivo y LISTA DE PRECIOS
-- ============================================================
def CostA3 (M : Model) : Prop :=
  ∃ w X Y, M.G w X Y ∧ ¬ ((∃ x, X x) ∧ M.JointEx w X ∧ M.JointEx w Y ∧ M.Disjoint X Y)
def CostA2 (M : Model) (w0 : M.W) : Prop :=
  ∃ Y : M.D → Prop, (∃ y, Y y) ∧ (∀ y, Y y → M.Cont w0 y) ∧ ∀ X, ¬ M.G w0 X Y
def CostST (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D) : Prop :=
  (∃ x, ST w0 x ∧ ¬ (M.E w0 x ∧ ∀ v, M.E v x → M.E v st)) ∨ ¬ M.Cont w0 st
def CostGDG (M : Model) (w0 : M.W) : Prop :=
  ∃ X Y v, M.G w0 X Y ∧ M.R w0 v ∧ M.JointEx v Y ∧ ¬ M.JointEx v X
def CostNB (M : Model) (w0 : M.W) : Prop :=
  ∃ Y : M.D → Prop, (∃ y1 y2, Y y1 ∧ Y y2 ∧ y1 ≠ y2) ∧ (∀ y, Y y → M.NecEx w0 y) ∧
    ∀ X, ¬ M.G w0 X Y
def CostDD (M : Model) (w0 : M.W) : Prop :=
  ∃ X Y0, M.G w0 X (M.Cont w0) ∧ (∃ y, Y0 y) ∧ (∀ y, Y0 y → M.Cont w0 y) ∧ ¬ M.G w0 X Y0
def CostCL (M : Model) (w0 : M.W) : Prop := ∃ u, M.NecEx w0 u ∧ ¬ Unlimited M w0 u
def CostDic (M : Model) (w0 : M.W) (Chancy Agential : (M.D → Prop) → Prop) : Prop :=
  ∃ X, M.IndeterministicPower w0 X (M.Cont w0) ∧ ¬ Chancy X ∧ ¬ Agential X
def CostCh (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (Chancy : (M.D → Prop) → Prop) : Prop :=
  ∃ X, Chancy X ∧ ∀ x, X x → ¬ ST w0 x

theorem a3_cost (M : Model) (h : ¬ M.AxA3) : CostA3 M :=
  Classical.byContradiction fun hc => h fun w X Y hG =>
    Classical.byContradiction fun hn => hc ⟨w, X, Y, hG, hn⟩
theorem a2_cost (M : Model) (w0 : M.W) (h : ¬ M.AxA2 w0) : CostA2 M w0 :=
  Classical.byContradiction fun hc => h fun Y hNE hAll =>
    Classical.byContradiction fun hn => hc ⟨Y, hNE, hAll, fun X hX => hn ⟨X, hX⟩⟩
theorem st_cost (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (h : ¬ STPrem M w0 ST st) : CostST M w0 ST st :=
  Classical.byContradiction fun hc => h
    ⟨fun x hx => Classical.byContradiction fun hn => hc (Or.inl ⟨x, hx, hn⟩),
     Classical.byContradiction fun hn => hc (Or.inr hn)⟩
-- Si st existe, la segunda rama es el precio de Oppy: st es necesario y "delgado".
theorem st_cost_thin (M : Model) (w0 : M.W) (st : M.D) (hE : M.E w0 st)
    (hC : ¬ M.Cont w0 st) : M.NecEx w0 st ∧ ¬ FixesContingent M w0 st :=
  have hN : M.NecEx w0 st :=
    ⟨hE, fun v hv => Classical.byContradiction fun hn => hC ⟨hE, v, hv, hn⟩⟩
  ⟨hN, (oppy_price M w0 st hN).2.2.1⟩
theorem gdg_cost (M : Model) (w0 : M.W) (h : ¬ GDG M w0) : CostGDG M w0 :=
  Classical.byContradiction fun hc => h fun X Y hG v hv hY =>
    Classical.byContradiction fun hn => hc ⟨X, Y, v, hG, hv, hY, hn⟩
theorem nb_cost (M : Model) (w0 : M.W) (h : ¬ M.NoBruteNecessaryMultiplicity w0) : CostNB M w0 :=
  Classical.byContradiction fun hc => h fun Y h2 hN =>
    Classical.byContradiction fun hn => hc ⟨Y, h2, hN, fun X hX => hn ⟨X, hX⟩⟩
theorem dd_cost (M : Model) (w0 : M.W) (h : ¬ DistDownCont M w0) : CostDD M w0 :=
  Classical.byContradiction fun hc => h fun X Y0 hG hNE hAll =>
    Classical.byContradiction fun hn => hc ⟨X, Y0, hG, hNE, hAll, hn⟩
theorem cl_cost (M : Model) (w0 : M.W) (h : ¬ ClarkeR M w0) : CostCL M w0 :=
  Classical.byContradiction fun hc => h fun u hN =>
    Classical.byContradiction fun hS =>
      hc ⟨u, hN, fun hU => hS ((stableFrom_iff_unlimited M w0 u hN.1).mpr hU)⟩
theorem dic_cost (M : Model) (w0 : M.W) (Chancy Agential : (M.D → Prop) → Prop)
    (h : ¬ Dichotomy M w0 Chancy Agential) : CostDic M w0 Chancy Agential :=
  Classical.byContradiction fun hc => h fun X hX =>
    Classical.byContradiction fun hn =>
      hc ⟨X, hX, fun c => hn (Or.inl c), fun a => hn (Or.inr a)⟩
theorem ch_cost (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (Chancy : (M.D → Prop) → Prop)
    (h : ¬ ChanceNeedsST M w0 ST Chancy) : CostCh M w0 ST Chancy :=
  Classical.byContradiction fun hc => h fun X hX =>
    Classical.byContradiction fun hn => hc ⟨X, hX, fun x hx hs => hn ⟨x, hx, hs⟩⟩

-- LISTA DE PRECIOS: quien niega la conclusión paga AL MENOS uno de los nueve precios.
theorem first_ground_disjunctive (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop)
    (hNo : ¬ ∃ u, FirstGround M w0 ST Chancy Agential u ∧
      ∀ v, FirstGround M w0 ST Chancy Agential v → v = u) :
    CostA3 M ∨ CostA2 M w0 ∨ CostST M w0 ST st ∨ CostGDG M w0 ∨ CostNB M w0 ∨
    CostDD M w0 ∨ CostCL M w0 ∨ CostDic M w0 Chancy Agential ∨ CostCh M w0 ST Chancy := by
  apply Classical.byContradiction
  intro hC
  apply hNo
  apply first_ground_theorem M w0 ST st Chancy Agential
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro h
    apply hC
    apply Or.inl
    exact a3_cost M h
  · apply Classical.byContradiction
    intro h
    apply hC
    apply Or.inr
    apply Or.inl
    exact a2_cost M w0 h
  · apply Classical.byContradiction
    intro h
    apply hC
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact st_cost M w0 ST st h
  · apply Classical.byContradiction
    intro h
    apply hC
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact gdg_cost M w0 h
  · apply Classical.byContradiction
    intro h
    apply hC
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact nb_cost M w0 h
  · apply Classical.byContradiction
    intro h
    apply hC
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact dd_cost M w0 h
  · apply Classical.byContradiction
    intro h
    apply hC
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact cl_cost M w0 h
  · apply Classical.byContradiction
    intro h
    apply hC
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact dic_cost M w0 Chancy Agential h
  · apply Classical.byContradiction
    intro h
    apply hC
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact ch_cost M w0 ST Chancy h

-- ============================================================
-- 70. CONSISTENCIA CONJUNTA de los nueve primitivos (modelo no trivial)
-- ============================================================
def ChM3 : (D3 → Prop) → Prop := fun X => ∃ x, X x ∧ ST_a .w0 x
def AgM3 : (D3 → Prop) → Prop := fun X => X .u

theorem e3_only_u (x : D3) (h : ∀ v : W3, E3 v x) : x = .u := by
  cases x with
  | u => rfl
  | a => exact (h .w2).elim
  | b => exact (h .w1).elim

theorem m3_gdg : GDG M3 .w0 := by
  intro X Y hG v _ _ x hx
  have e : x = .u := (hG.1 x).mp hx
  rw [e]
  cases v <;> exact trivial

theorem m3_distDownCont : DistDownCont M3 .w0 := by
  intro X Y0 hG hNE hAll
  refine ⟨hG.1, hNE, fun y hy => ⟨(hAll y hy).1, fun heq => ?_⟩⟩
  rw [heq] at hy
  cases (hAll .u hy).2 with
  | intro v hv => cases v <;> exact hv.2 trivial

theorem m3_clarkeR : ClarkeR M3 .w0 := clarkeR_of_trans M3 .w0 (fun _ _ _ _ _ => trivial)

theorem m3_dichotomy : Dichotomy M3 .w0 ChM3 AgM3 := fun _ hX => Or.inr ((hX.1.1 .u).mpr rfl)

theorem m3_primitives : Primitives M3 .w0 ST_a .a ChM3 AgM3 :=
  ⟨m3_core.A3, m3_core.A2, m3_stprem_a, m3_gdg, m3_all_layers.2.2.2.2, m3_distDownCont,
   m3_clarkeR, m3_dichotomy, fun _ h => h⟩

-- Los nueve primitivos son conjuntamente satisfacibles en un modelo con dos
-- contingentes distintos, tres mundos y un poder indeterminista genuino.
theorem first_ground_premises_consistent :
    Primitives M3 .w0 ST_a .a ChM3 AgM3 ∧
    (∃ x y, M3.Cont .w0 x ∧ M3.Cont .w0 y ∧ x ≠ y) ∧
    ∃ z, FirstGround M3 .w0 ST_a ChM3 AgM3 z ∧
      ∀ v, FirstGround M3 .w0 ST_a ChM3 AgM3 v → v = z :=
  ⟨m3_primitives,
   ⟨.a, .b, ⟨trivial, .w2, trivial, fun h => h⟩, ⟨trivial, .w1, trivial, fun h => h⟩,
    fun h => D3.noConfusion h⟩,
   first_ground_theorem M3 .w0 ST_a .a ChM3 AgM3 m3_primitives⟩

-- ============================================================
-- 71. INDEPENDENCIA: un contramodelo por primitivo (los otros 8 valen,
--     el primitivo falla y NO existe primer fundamento)
-- ============================================================
-- (1) sin A3: autofundamentación permitida.
def MA3 : Model where
  W := W3
  R := fun _ _ => True
  D := D3
  E := E3
  G := fun _ X Y => (∀ x, X x ↔ x = .u) ∧ (∃ y, Y y)

theorem fg_mut_A3 :
    ¬ MA3.AxA3 ∧ MA3.AxA2 .w0 ∧ STPrem MA3 .w0 ST_a .a ∧ GDG MA3 .w0 ∧
    MA3.NoBruteNecessaryMultiplicity .w0 ∧ DistDownCont MA3 .w0 ∧ ClarkeR MA3 .w0 ∧
    Dichotomy MA3 .w0 ChM3 AgM3 ∧ ChanceNeedsST MA3 .w0 ST_a ChM3 ∧
    ¬ ∃ z, FirstGround MA3 .w0 ST_a ChM3 AgM3 z := by
  refine ⟨fun h => (h .w0 (fun x => x = .u) (fun y => y = .u)
      ⟨fun _ => Iff.rfl, .u, rfl⟩).2.2.2 .u rfl rfl,
    fun Y hNE _ => ⟨fun x => x = .u, fun _ => Iff.rfl, hNE⟩,
    m3_stprem_a, ?_, ?_, fun X Y0 hG hNE _ => ⟨hG.1, hNE⟩,
    clarkeR_of_trans MA3 .w0 (fun _ _ _ _ _ => trivial),
    fun _ hX => Or.inr ((hX.1.1 .u).mpr rfl), fun _ h => h, ?_⟩
  · intro X Y hG v _ _ x hx
    have e : x = .u := (hG.1 x).mp hx
    rw [e]
    cases v <;> exact trivial
  · intro Y h2 _
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h => exact ⟨fun x => x = .u, fun _ => Iff.rfl, y1, h.1⟩
  · intro h
    cases h with
    | intro z hu => exact hu.2.2.2.1 (fun x => x = .u) ⟨fun _ => Iff.rfl, z, rfl⟩

-- (2) sin A2: ninguna fundamentación.
def MA2 : Model where
  W := W3
  R := fun _ _ => True
  D := D3
  E := E3
  G := fun _ _ _ => False

theorem fg_mut_A2 :
    MA2.AxA3 ∧ ¬ MA2.AxA2 .w0 ∧ STPrem MA2 .w0 ST_a .a ∧ GDG MA2 .w0 ∧
    MA2.NoBruteNecessaryMultiplicity .w0 ∧ DistDownCont MA2 .w0 ∧ ClarkeR MA2 .w0 ∧
    Dichotomy MA2 .w0 ChM3 AgM3 ∧ ChanceNeedsST MA2 .w0 ST_a ChM3 ∧
    ¬ ∃ z, FirstGround MA2 .w0 ST_a ChM3 AgM3 z := by
  have hCa : MA2.Cont .w0 .a := ⟨trivial, .w2, trivial, fun h => h⟩
  refine ⟨fun _ _ _ h => h.elim, ?_, m3_stprem_a, fun _ _ h => h.elim, ?_,
    fun _ _ h => h.elim, clarkeR_of_trans MA2 .w0 (fun _ _ _ _ _ => trivial),
    fun _ hX => hX.1.elim, fun _ h => h, ?_⟩
  · intro h
    cases h (fun y => y = .a) ⟨.a, rfl⟩ (fun y hy => by rw [hy]; exact hCa) with
    | intro _ hX => exact hX
  · intro Y h2 hN
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h =>
        exfalso
        apply h.2.2
        rw [e3_only_u y1 (fun v => (hN y1 h.1).2 v trivial),
            e3_only_u y2 (fun v => (hN y2 h.2.1).2 v trivial)]
  · intro h
    cases h with
    | intro z hu =>
      cases hu.2.2.2.2.2.2.1 (fun y => y = .a) ⟨.a, rfl⟩ (fun y hy => by rw [hy]; exact hCa) with
      | intro _ hX => exact hX.1

-- (3) sin STPrem: lo espaciotemporal incluye al necesario (Oppy).
theorem fg_mut_ST :
    M3.AxA3 ∧ M3.AxA2 .w0 ∧ ¬ STPrem M3 .w0 ST_m3 .a ∧ GDG M3 .w0 ∧
    M3.NoBruteNecessaryMultiplicity .w0 ∧ DistDownCont M3 .w0 ∧ ClarkeR M3 .w0 ∧
    Dichotomy M3 .w0 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) AgM3 ∧
    ChanceNeedsST M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) ∧
    ¬ ∃ z, FirstGround M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) AgM3 z := by
  refine ⟨m3_core.A3, m3_core.A2, fun h => (h.1 .u rfl).2 .w2 trivial, m3_gdg,
    m3_all_layers.2.2.2.2, m3_distDownCont, m3_clarkeR,
    fun _ hX => Or.inr ((hX.1.1 .u).mpr rfl), fun _ h => h, ?_⟩
  intro h
  cases h with
  | intro z hu => exact hu.2.2.2.2.1 (e3_only_u z (fun v => hu.1.2 v trivial))

-- (4) sin GDG: un contingente k fundamenta al necesario z.
inductive DK where | u | c | k

def EK2 : W2 → DK → Prop
  | .w0, _ => True
  | .w1, .u => True
  | .w1, .c => False
  | .w1, .k => False

def MGd : Model where
  W := W2
  R := fun _ _ => True
  D := DK
  E := EK2
  G := fun w X Y => w = .w0 ∧
    (((∀ x, X x ↔ x = .u) ∧ (∃ y, Y y) ∧ ∀ y, Y y → y ≠ .u) ∨
     ((∀ x, X x ↔ x = .k) ∧ ∀ y, Y y ↔ y = .u))

def ST_c : W2 → DK → Prop := fun _ x => x = .c

theorem dk_only_u (x : DK) (h : ∀ v : W2, EK2 v x) : x = .u := by
  cases x with
  | u => rfl
  | c => exact (h .w1).elim
  | k => exact (h .w1).elim

theorem mgd_not_cont_u : ¬ MGd.Cont .w0 .u := fun h => by
  cases h.2 with
  | intro v hv => cases v <;> exact hv.2 trivial

theorem fg_mut_GDG :
    MGd.AxA3 ∧ MGd.AxA2 .w0 ∧ STPrem MGd .w0 ST_c .c ∧ ¬ GDG MGd .w0 ∧
    MGd.NoBruteNecessaryMultiplicity .w0 ∧ DistDownCont MGd .w0 ∧ ClarkeR MGd .w0 ∧
    Dichotomy MGd .w0 (fun X => ∃ x, X x ∧ ST_c .w0 x) (fun X => X .u) ∧
    ChanceNeedsST MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x) ∧
    ¬ ∃ z, FirstGround MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x) (fun X => X .u) z := by
  have hNoU : ∀ (X : DK → Prop), MGd.G .w0 X (MGd.Cont .w0) → ∀ x, X x ↔ x = .u := by
    intro X hX
    cases hX.2 with
    | inl h => exact h.1
    | inr h => exact absurd ((h.2 .u).mpr rfl) mgd_not_cont_u
  refine ⟨?_, ?_, ⟨fun x hx => by rw [show x = .c from hx]; exact ⟨trivial, fun _ h => h⟩,
      trivial, .w1, trivial, fun h => h⟩, ?_, ?_, ?_,
    clarkeR_of_trans MGd .w0 (fun _ _ _ _ _ => trivial),
    fun X hX => Or.inr ((hNoU X hX.1 .u).mpr rfl), fun _ h => h, ?_⟩
  · intro w X Y hG
    cases hG with
    | intro hw hb =>
      subst hw
      cases hb with
      | inl h =>
        exact ⟨⟨.u, (h.1 .u).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial,
          fun x hx hy => h.2.2 x hy ((h.1 x).mp hx)⟩
      | inr h =>
        refine ⟨⟨.k, (h.1 .k).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
        intro x hx hy
        have e1 : x = .k := (h.1 x).mp hx
        have e2 : x = .u := (h.2 x).mp hy
        rw [e1] at e2
        cases e2
  · intro Y hNE hAll
    exact ⟨fun x => x = .u, rfl, Or.inl ⟨fun _ => Iff.rfl, hNE, fun y hy e => by
      rw [e] at hy; exact mgd_not_cont_u (hAll .u hy)⟩⟩
  · intro h
    exact (h (fun x => x = .k) (fun y => y = .u) ⟨rfl, Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩
      .w1 trivial (fun y hy => by rw [show y = .u from hy]; exact trivial) .k rfl)
  · intro Y h2 hN
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h =>
        exfalso
        apply h.2.2
        rw [dk_only_u y1 (fun v => (hN y1 h.1).2 v trivial),
            dk_only_u y2 (fun v => (hN y2 h.2.1).2 v trivial)]
  · intro X Y0 hG hNE hAll
    refine ⟨rfl, Or.inl ⟨hNoU X hG, hNE, fun y hy e => ?_⟩⟩
    rw [e] at hy
    exact mgd_not_cont_u (hAll .u hy)
  · intro h
    cases h with
    | intro z hu =>
      have e : z = .u := dk_only_u z (fun v => hu.1.2 v trivial)
      subst e
      exact hu.2.2.2.1 (fun x => x = .k) ⟨rfl, Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩

-- (5) sin NoBrute: dos necesarios u1, u2 sin fundamento conjunto.
inductive DN2 where | u1 | u2 | c

def EN2 : W2 → DN2 → Prop
  | .w0, _ => True
  | .w1, .u1 => True
  | .w1, .u2 => True
  | .w1, .c => False

def MNb : Model where
  W := W2
  R := fun _ _ => True
  D := DN2
  E := EN2
  G := fun w X Y => w = .w0 ∧ (∀ x, X x ↔ (x = .u1 ∨ x = .u2)) ∧ (∃ y, Y y) ∧ ∀ y, Y y → y = .c

def ST_c2 : W2 → DN2 → Prop := fun _ x => x = .c

theorem mnb_cont_c (y : DN2) (h : MNb.Cont .w0 y) : y = .c := by
  cases y with
  | u1 => cases h.2 with | intro v hv => cases v <;> exact (hv.2 trivial).elim
  | u2 => cases h.2 with | intro v hv => cases v <;> exact (hv.2 trivial).elim
  | c => rfl

theorem fg_mut_NoBrute :
    MNb.AxA3 ∧ MNb.AxA2 .w0 ∧ STPrem MNb .w0 ST_c2 .c ∧ GDG MNb .w0 ∧
    ¬ MNb.NoBruteNecessaryMultiplicity .w0 ∧ DistDownCont MNb .w0 ∧ ClarkeR MNb .w0 ∧
    Dichotomy MNb .w0 (fun X => ∃ x, X x ∧ ST_c2 .w0 x) (fun X => X .u1) ∧
    ChanceNeedsST MNb .w0 ST_c2 (fun X => ∃ x, X x ∧ ST_c2 .w0 x) ∧
    ¬ ∃ z, FirstGround MNb .w0 ST_c2 (fun X => ∃ x, X x ∧ ST_c2 .w0 x) (fun X => X .u1) z := by
  have hNecU : ∀ (x : DN2), (x = .u1 ∨ x = .u2) → MNb.NecEx .w0 x := by
    intro x hx
    cases hx with
    | inl e => rw [e]; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
    | inr e => rw [e]; exact ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
  have hCc : MNb.Cont .w0 .c := ⟨trivial, .w1, trivial, fun h => h⟩
  have hGC : MNb.G .w0 (fun x => x = .u1 ∨ x = .u2) (MNb.Cont .w0) :=
    ⟨rfl, fun _ => Iff.rfl, ⟨.c, hCc⟩, mnb_cont_c⟩
  refine ⟨?_, fun Y hNE hAll => ⟨fun x => x = .u1 ∨ x = .u2, rfl, fun _ => Iff.rfl, hNE,
      fun y hy => mnb_cont_c y (hAll y hy)⟩,
    ⟨fun x hx => by rw [show x = .c from hx]; exact ⟨trivial, fun _ h => h⟩, hCc⟩,
    ?_, ?_, fun X Y0 hG hNE hAll => ⟨rfl, hG.2.1, hNE, fun y hy => mnb_cont_c y (hAll y hy)⟩,
    clarkeR_of_trans MNb .w0 (fun _ _ _ _ _ => trivial),
    fun _ hX => Or.inr ((hX.1.2.1 .u1).mpr (Or.inl rfl)), fun _ h => h, ?_⟩
  · intro w X Y hG
    cases hG with
    | intro hw hb =>
      subst hw
      refine ⟨⟨.u1, (hb.1 .u1).mpr (Or.inl rfl)⟩, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
      intro x hx hy
      have e := hb.2.2 x hy
      rw [e] at hx
      cases (hb.1 .c).mp hx with
      | inl h => cases h
      | inr h => cases h
  · intro X Y hG v _ _ x hx
    cases (hG.2.1 x).mp hx with
    | inl e => rw [e]; cases v <;> exact trivial
    | inr e => rw [e]; cases v <;> exact trivial
  · intro h
    cases h (fun y => y = .u1 ∨ y = .u2) ⟨.u1, .u2, Or.inl rfl, Or.inr rfl, fun e => DN2.noConfusion e⟩
      hNecU with
    | intro X hX =>
      have e := hX.2.2.2 .u1 (Or.inl rfl)
      cases e
  · intro h
    cases h with
    | intro z hu =>
      have e1 : DN2.u1 = z := (hu.2.2.2.2.2.1 _ hGC .u1).mp (Or.inl rfl)
      have e2 : DN2.u2 = z := (hu.2.2.2.2.2.1 _ hGC .u2).mp (Or.inr rfl)
      rw [← e2] at e1
      cases e1

-- (6) sin DistDownCont: el fundamento de Cont no fundamenta {a}; sólo {b} lo hace.
def EDD : W3 → D3 → Prop
  | .w0, _ => True
  | .w1, .u => True
  | .w1, .a => False
  | .w1, .b => True
  | .w2, .u => True
  | .w2, .a => False
  | .w2, .b => False

def MDd : Model where
  W := W3
  R := fun _ _ => True
  D := D3
  E := EDD
  G := fun w X Y => w = .w0 ∧
    (((∀ x, X x ↔ x = .u) ∧ ((∀ y, Y y ↔ (y = .a ∨ y = .b)) ∨ (∀ y, Y y ↔ y = .b))) ∨
     ((∀ x, X x ↔ x = .b) ∧ ∀ y, Y y ↔ y = .a))

theorem mdd_cont_iff (y : D3) : MDd.Cont .w0 y ↔ (y = .a ∨ y = .b) := by
  constructor
  · intro h
    cases y with
    | u => cases h.2 with | intro v hv => cases v <;> exact (hv.2 trivial).elim
    | a => exact Or.inl rfl
    | b => exact Or.inr rfl
  · intro h
    cases h with
    | inl e => rw [e]; exact ⟨trivial, .w1, trivial, fun h => h⟩
    | inr e => rw [e]; exact ⟨trivial, .w2, trivial, fun h => h⟩

theorem mdd_only_u (x : D3) (h : ∀ v : W3, EDD v x) : x = .u := by
  cases x with
  | u => rfl
  | a => exact False.elim (h .w1)
  | b => exact False.elim (h .w2)

theorem fg_mut_DistDown :
    MDd.AxA3 ∧ MDd.AxA2 .w0 ∧ STPrem MDd .w0 ST_a .a ∧ GDG MDd .w0 ∧
    MDd.NoBruteNecessaryMultiplicity .w0 ∧ ¬ DistDownCont MDd .w0 ∧ ClarkeR MDd .w0 ∧
    Dichotomy MDd .w0 ChM3 AgM3 ∧ ChanceNeedsST MDd .w0 ST_a ChM3 ∧
    ¬ ∃ z, FirstGround MDd .w0 ST_a ChM3 AgM3 z := by
  have hCa : MDd.Cont .w0 .a := (mdd_cont_iff .a).mpr (Or.inl rfl)
  have hGC : MDd.G .w0 (fun x => x = .u) (MDd.Cont .w0) :=
    ⟨rfl, Or.inl ⟨fun _ => Iff.rfl, Or.inl mdd_cont_iff⟩⟩
  have hNotA : ∀ X, ¬ MDd.G .w0 X (fun y => y = .a) ∨ ¬ ∀ x, X x ↔ x = .u := by
    intro X
    apply Classical.byContradiction
    intro hn
    have hG : MDd.G .w0 X (fun y => y = .a) :=
      Classical.byContradiction fun h => hn (Or.inl h)
    have hX : ∀ x, X x ↔ x = .u := Classical.byContradiction fun h => hn (Or.inr h)
    cases hG.2 with
    | inl h1 =>
      cases h1.2 with
      | inl h2 =>
        have e : D3.b = D3.a := (h2 .b).mpr (Or.inr rfl)
        cases e
      | inr h2 =>
        have e : D3.a = D3.b := (h2 .a).mp rfl
        cases e
    | inr h1 =>
      have e : D3.u = D3.b := (h1.1 .u).mp ((hX .u).mpr rfl)
      cases e
  have hAg : ∀ X, MDd.G .w0 X (MDd.Cont .w0) → X .u := by
    intro X hX
    cases hX.2 with
    | inl h => exact (h.1 .u).mpr rfl
    | inr h =>
      have e : D3.b = D3.a := (h.2 .b).mp ((mdd_cont_iff .b).mpr (Or.inr rfl))
      cases e
  refine ⟨?_, ?_, ⟨fun x hx => by rw [show x = .a from hx]; exact ⟨trivial, fun _ h => h⟩, hCa⟩,
    ?_, ?_, ?_, clarkeR_of_trans MDd .w0 (fun _ _ _ _ _ => trivial),
    fun X hX => Or.inr (hAg X hX.1), fun _ h => h, ?_⟩
  · intro w X Y hG
    cases hG with
    | intro hw hb =>
      subst hw
      cases hb with
      | inl h =>
        refine ⟨⟨.u, (h.1 .u).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
        intro x hx hy
        have e := (h.1 x).mp hx
        rw [e] at hy
        cases h.2 with
        | inl h2 =>
          cases (h2 .u).mp hy with
          | inl e => cases e
          | inr e => cases e
        | inr h2 => cases (h2 .u).mp hy
      | inr h =>
        refine ⟨⟨.b, (h.1 .b).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
        intro x hx hy
        have e1 := (h.1 x).mp hx
        have e2 := (h.2 x).mp hy
        rw [e1] at e2
        cases e2
  · intro Y hNE hAll
    have hYsub : ∀ y, Y y → y = .a ∨ y = .b := fun y hy => (mdd_cont_iff y).mp (hAll y hy)
    cases Classical.em (Y .a) with
    | inl ha =>
      cases Classical.em (Y .b) with
      | inl hb =>
        refine ⟨fun x => x = .u, rfl, Or.inl ⟨fun _ => Iff.rfl, Or.inl fun y => ⟨hYsub y, ?_⟩⟩⟩
        intro h
        cases h with
        | inl e => rw [e]; exact ha
        | inr e => rw [e]; exact hb
      | inr hb =>
        refine ⟨fun x => x = .b, rfl, Or.inr ⟨fun _ => Iff.rfl, fun y => ⟨?_, ?_⟩⟩⟩
        · intro hy
          cases hYsub y hy with
          | inl e => exact e
          | inr e => rw [e] at hy; exact absurd hy hb
        · intro e
          rw [e]
          exact ha
    | inr ha =>
      cases Classical.em (Y .b) with
      | inl hb =>
        refine ⟨fun x => x = .u, rfl, Or.inl ⟨fun _ => Iff.rfl, Or.inr fun y => ⟨?_, ?_⟩⟩⟩
        · intro hy
          cases hYsub y hy with
          | inl e => rw [e] at hy; exact absurd hy ha
          | inr e => exact e
        · intro e
          rw [e]
          exact hb
      | inr hb =>
        exfalso
        cases hNE with
        | intro y hy =>
          cases hYsub y hy with
          | inl e => rw [e] at hy; exact ha hy
          | inr e => rw [e] at hy; exact hb hy
  · intro X Y hG v _ hY x hx
    cases hG.2 with
    | inl h =>
      rw [(h.1 x).mp hx]
      cases v <;> exact trivial
    | inr h =>
      rw [(h.1 x).mp hx]
      have ha := hY .a ((h.2 .a).mpr rfl)
      cases v with
      | w0 => exact trivial
      | w1 => exact False.elim ha
      | w2 => exact False.elim ha
  · intro Y h2 hN
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h =>
        exfalso
        apply h.2.2
        rw [mdd_only_u y1 (fun v => (hN y1 h.1).2 v trivial),
            mdd_only_u y2 (fun v => (hN y2 h.2.1).2 v trivial)]
  · intro h
    cases hNotA (fun x => x = .u) with
    | inl h1 => exact h1 (h _ (fun y => y = .a) hGC ⟨.a, rfl⟩ (fun y hy => by rw [hy]; exact hCa))
    | inr h1 => exact h1 (fun _ => Iff.rfl)
  · intro h
    cases h with
    | intro z hz =>
      have e : z = .u := mdd_only_u z (fun v => hz.1.2 v trivial)
      subst e
      cases hz.2.2.2.2.2.2.1 (fun y => y = .a) ⟨.a, rfl⟩ (fun y hy => by rw [hy]; exact hCa) with
      | intro X hX =>
        cases hNotA X with
        | inl h1 => exact h1 hX.1
        | inr h1 => exact h1 hX.2

-- (7) sin ClarkeR: marco NO transitivo q0 → qv → qz; u necesario en q0 pero
-- ausente en qz (alcanzable en dos pasos).
inductive WQ where | q0 | qv | qz
inductive DQ where | u | c

def RQ : WQ → WQ → Prop
  | .q0, .qv => True
  | .qv, .qz => True
  | _, _ => False

def EQ : WQ → DQ → Prop
  | .q0, _ => True
  | .qv, .u => True
  | _, _ => False

def MQ : Model where
  W := WQ
  R := RQ
  D := DQ
  E := EQ
  G := fun w X Y => w = .q0 ∧ (∀ x, X x ↔ x = .u) ∧ (∃ y, Y y) ∧ ∀ y, Y y → y = .c

def ST_q : WQ → DQ → Prop := fun _ x => x = .c

theorem mq_nec_u : MQ.NecEx .q0 .u := by
  refine ⟨trivial, fun v hv => ?_⟩
  cases v with
  | q0 => exact False.elim hv
  | qv => exact trivial
  | qz => exact False.elim hv

theorem mq_cont_only_c (y : DQ) (h : MQ.Cont .q0 y) : y = .c := by
  cases y with
  | u =>
    cases h.2 with
    | intro v hv => exact False.elim (hv.2 (mq_nec_u.2 v hv.1))
  | c => rfl

theorem mq_only_u (x : DQ) (h : MQ.NecEx .q0 x) : x = .u := by
  cases x with
  | u => rfl
  | c => exact False.elim (h.2 .qv trivial)

theorem fg_mut_Clarke :
    MQ.AxA3 ∧ MQ.AxA2 .q0 ∧ STPrem MQ .q0 ST_q .c ∧ GDG MQ .q0 ∧
    MQ.NoBruteNecessaryMultiplicity .q0 ∧ DistDownCont MQ .q0 ∧ ¬ ClarkeR MQ .q0 ∧
    Dichotomy MQ .q0 (fun X => ∃ x, X x ∧ ST_q .q0 x) (fun X => X .u) ∧
    ChanceNeedsST MQ .q0 ST_q (fun X => ∃ x, X x ∧ ST_q .q0 x) ∧
    ¬ ∃ z, FirstGround MQ .q0 ST_q (fun X => ∃ x, X x ∧ ST_q .q0 x) (fun X => X .u) z := by
  refine ⟨?_, fun Y hNE hAll => ⟨fun x => x = .u, rfl, fun _ => Iff.rfl, hNE,
      fun y hy => mq_cont_only_c y (hAll y hy)⟩,
    ⟨fun x hx => by rw [show x = .c from hx]; exact ⟨trivial, fun _ h => h⟩,
      trivial, .qv, trivial, fun h => h⟩, ?_, ?_,
    fun X Y0 hG hNE hAll => ⟨rfl, hG.2.1, hNE, fun y hy => mq_cont_only_c y (hAll y hy)⟩,
    fun h => h .u mq_nec_u 1 .qv .qz ⟨.qv, trivial, rfl⟩ trivial trivial,
    fun _ hX => Or.inr ((hX.1.2.1 .u).mpr rfl), fun _ h => h, ?_⟩
  · intro w X Y hG
    cases hG with
    | intro hw hb =>
      subst hw
      refine ⟨⟨.u, (hb.1 .u).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
      intro x hx hy
      have e1 := (hb.1 x).mp hx
      have e2 := hb.2.2 x hy
      rw [e1] at e2
      cases e2
  · intro X Y hG v hv _ x hx
    rw [(hG.2.1 x).mp hx]
    exact mq_nec_u.2 v hv
  · intro Y h2 hN
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h =>
        exfalso
        apply h.2.2
        rw [mq_only_u y1 (hN y1 h.1), mq_only_u y2 (hN y2 h.2.1)]
  · intro h
    cases h with
    | intro z hz =>
      have e := mq_only_u z hz.1
      subst e
      exact hz.2.2.1 2 .qz ⟨.qv, trivial, .qz, trivial, rfl⟩

-- (8) sin Dicotomía y (9) sin ChanceNeedsST: sobre M3.
theorem fg_mut_Dichotomy :
    M3.AxA3 ∧ M3.AxA2 .w0 ∧ STPrem M3 .w0 ST_a .a ∧ GDG M3 .w0 ∧
    M3.NoBruteNecessaryMultiplicity .w0 ∧ DistDownCont M3 .w0 ∧ ClarkeR M3 .w0 ∧
    ¬ Dichotomy M3 .w0 (fun _ => False) (fun _ => False) ∧
    ChanceNeedsST M3 .w0 ST_a (fun _ => False) ∧
    ¬ ∃ z, FirstGround M3 .w0 ST_a (fun _ => False) (fun _ => False) z :=
  ⟨m3_core.A3, m3_core.A2, m3_stprem_a, m3_gdg, m3_all_layers.2.2.2.2, m3_distDownCont,
   m3_clarkeR, agency_needs_dichotomy.2, fun _ h => h.elim,
   fun ⟨_, hz⟩ => match hz.2.2.2.2.2.2.2.2.2 with | ⟨_, hX⟩ => hX.2.2.1⟩

theorem fg_mut_ChanceST :
    M3.AxA3 ∧ M3.AxA2 .w0 ∧ STPrem M3 .w0 ST_a .a ∧ GDG M3 .w0 ∧
    M3.NoBruteNecessaryMultiplicity .w0 ∧ DistDownCont M3 .w0 ∧ ClarkeR M3 .w0 ∧
    Dichotomy M3 .w0 (fun _ => True) (fun _ => False) ∧
    ¬ ChanceNeedsST M3 .w0 ST_a (fun _ => True) ∧
    ¬ ∃ z, FirstGround M3 .w0 ST_a (fun _ => True) (fun _ => False) z :=
  ⟨m3_core.A3, m3_core.A2, m3_stprem_a, m3_gdg, m3_all_layers.2.2.2.2, m3_distDownCont,
   m3_clarkeR, fun _ _ => Or.inl trivial, agency_needs_chance_premise.2.2.2.2.2,
   fun ⟨_, hz⟩ => match hz.2.2.2.2.2.2.2.2.2 with | ⟨_, hX⟩ => hX.2.2.1⟩

-- TABLA DE MUTANTES del conjunto primitivo: cada primitivo es independiente
-- de los otros ocho y necesario para la conclusión.
theorem fg_mutant_table :
    (¬ MA3.AxA3 ∧ ¬ ∃ z, FirstGround MA3 .w0 ST_a ChM3 AgM3 z) ∧
    (¬ MA2.AxA2 .w0 ∧ ¬ ∃ z, FirstGround MA2 .w0 ST_a ChM3 AgM3 z) ∧
    (¬ STPrem M3 .w0 ST_m3 .a ∧
      ¬ ∃ z, FirstGround M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) AgM3 z) ∧
    (¬ GDG MGd .w0 ∧
      ¬ ∃ z, FirstGround MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x) (fun X => X .u) z) ∧
    (¬ MNb.NoBruteNecessaryMultiplicity .w0 ∧
      ¬ ∃ z, FirstGround MNb .w0 ST_c2 (fun X => ∃ x, X x ∧ ST_c2 .w0 x) (fun X => X .u1) z) ∧
    (¬ DistDownCont MDd .w0 ∧ ¬ ∃ z, FirstGround MDd .w0 ST_a ChM3 AgM3 z) ∧
    (¬ ClarkeR MQ .q0 ∧
      ¬ ∃ z, FirstGround MQ .q0 ST_q (fun X => ∃ x, X x ∧ ST_q .q0 x) (fun X => X .u) z) ∧
    (¬ Dichotomy M3 .w0 (fun _ => False) (fun _ => False) ∧
      ¬ ∃ z, FirstGround M3 .w0 ST_a (fun _ => False) (fun _ => False) z) ∧
    (¬ ChanceNeedsST M3 .w0 ST_a (fun _ => True) ∧
      ¬ ∃ z, FirstGround M3 .w0 ST_a (fun _ => True) (fun _ => False) z) :=
  ⟨⟨fg_mut_A3.1, fg_mut_A3.2.2.2.2.2.2.2.2.2⟩,
   ⟨fg_mut_A2.2.1, fg_mut_A2.2.2.2.2.2.2.2.2.2⟩,
   ⟨fg_mut_ST.2.2.1, fg_mut_ST.2.2.2.2.2.2.2.2.2⟩,
   ⟨fg_mut_GDG.2.2.2.1, fg_mut_GDG.2.2.2.2.2.2.2.2.2⟩,
   ⟨fg_mut_NoBrute.2.2.2.2.1, fg_mut_NoBrute.2.2.2.2.2.2.2.2.2⟩,
   ⟨fg_mut_DistDown.2.2.2.2.2.1, fg_mut_DistDown.2.2.2.2.2.2.2.2.2⟩,
   ⟨fg_mut_Clarke.2.2.2.2.2.2.1, fg_mut_Clarke.2.2.2.2.2.2.2.2.2⟩,
   ⟨fg_mut_Dichotomy.2.2.2.2.2.2.2.1, fg_mut_Dichotomy.2.2.2.2.2.2.2.2.2⟩,
   ⟨fg_mut_ChanceST.2.2.2.2.2.2.2.2.1, fg_mut_ChanceST.2.2.2.2.2.2.2.2.2⟩⟩

-- ============================================================
-- 72. INVARIANCIA MÁS ALLÁ DE BIYECCIONES: morfismos con mapa de dominio
--     SOBREYECTIVO (no necesariamente inyectivo)
-- ============================================================
structure PMorS (M N : Model) where
  fW : M.W → N.W
  fD : M.D → N.D
  surjD : ∀ d', ∃ d, fD d = d'
  forth : ∀ w v, M.R w v → N.R (fW w) (fW v)
  back : ∀ w v', N.R (fW w) v' → ∃ v, M.R w v ∧ fW v = v'
  hE : ∀ w d, M.E w d ↔ N.E (fW w) (fD d)
  hG : ∀ w (X' Y' : N.D → Prop), N.G (fW w) X' Y' →
    M.G w (fun d => X' (fD d)) (fun d => Y' (fD d))

theorem pmorS_cont {M N : Model} (p : PMorS M N) (w : M.W) (d : M.D) :
    M.Cont w d ↔ N.Cont (p.fW w) (p.fD d) := by
  constructor
  · intro h
    cases h.2 with
    | intro v hv =>
      exact ⟨(p.hE w d).mp h.1, p.fW v, p.forth w v hv.1, fun hn => hv.2 ((p.hE v d).mpr hn)⟩
  · intro h
    cases h.2 with
    | intro v' hv' =>
      cases p.back w v' hv'.1 with
      | intro v hv =>
        refine ⟨(p.hE w d).mpr h.1, v, hv.1, fun hn => hv'.2 ?_⟩
        rw [← hv.2]
        exact (p.hE v d).mp hn

-- Transferencia del fundamento necesario de N a M a lo largo de un PMorS.
theorem pmorS_transfer_ground {M N : Model} (p : PMorS M N) (w0 : M.W)
    (ax : N.CoreAxioms (p.fW w0)) :
    ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ z, X z) ∧ ∀ z, X z → M.NecEx w0 z := by
  cases Model.theorem1b_pure_necessary_ground N (p.fW w0) ax with
  | intro X' hX' =>
    have hM := p.hG w0 X' _ hX'.1
    have e : (fun d => N.Cont (p.fW w0) (p.fD d)) = M.Cont w0 :=
      funext fun d => propext (pmorS_cont p w0 d).symm
    rw [e] at hM
    refine ⟨fun d => X' (p.fD d), hM, ?_, ?_⟩
    · cases hX'.2.1 with
      | intro d' hd' =>
        cases p.surjD d' with
        | intro d hd => exact ⟨d, show X' (p.fD d) by rw [hd]; exact hd'⟩
    · intro d hd
      have hN := hX'.2.2.1 (p.fD d) hd
      exact ⟨(p.hE w0 d).mpr hN.1,
        fun v hv => (p.hE v d).mpr (hN.2 (p.fW v) (p.forth w0 v hv))⟩

-- Construcción canónica: retroimagen de N a lo largo de cualquier f sobreyectiva.
def pullback (N : Model) (D : Type) (f : D → N.D) : Model where
  W := N.W
  R := N.R
  D := D
  E := fun w d => N.E w (f d)
  G := fun w X Y => ∃ (X' Y' : N.D → Prop), N.G w X' Y' ∧
    (∀ d, X d ↔ X' (f d)) ∧ (∀ d, Y d ↔ Y' (f d))

def pullbackMor (N : Model) (D : Type) (f : D → N.D) (hs : ∀ d', ∃ d, f d = d') :
    PMorS (pullback N D f) N where
  fW := fun w => w
  fD := f
  surjD := hs
  forth := fun _ _ h => h
  back := fun _ v' h => ⟨v', h, rfl⟩
  hE := fun _ _ => Iff.rfl
  hG := fun _ X' Y' h => ⟨X', Y', h, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

-- Ejemplo NO inyectivo: duplicar u.
def dupU : Option D3 → D3
  | none => .u
  | some d => d

def M3dup : Model := pullback M3 (Option D3) dupU

theorem dupU_not_injective : dupU none = dupU (some .u) ∧ (none : Option D3) ≠ some .u :=
  ⟨rfl, fun h => by cases h⟩

-- La EXISTENCIA de un fundamento necesario es invariante...
theorem m3dup_ground :
    ∃ X, M3dup.G W3.w0 X (M3dup.Cont W3.w0) ∧ (∃ z, X z) ∧
      ∀ z, X z → M3dup.NecEx W3.w0 z :=
  pmorS_transfer_ground (pullbackMor M3 (Option D3) dupU (fun d => ⟨some d, rfl⟩)) W3.w0 m3_core

-- ...pero la UNICIDAD no: la duplicación crea dos necesarios distintos y viola
-- NoBrute. Hallazgo honesto: el primitivo P5 (y con él el "∃!") sólo es
-- invariante bajo morfismos inyectivos en el dominio (§58, PMor).
theorem m3dup_breaks_uniqueness :
    M3dup.NecEx W3.w0 none ∧ M3dup.NecEx W3.w0 (some .u) ∧ (none : Option D3) ≠ some .u ∧
    ¬ M3dup.NoBruteNecessaryMultiplicity W3.w0 := by
  have hN1 : M3dup.NecEx W3.w0 none := ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
  have hN2 : M3dup.NecEx W3.w0 (some .u) := ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
  refine ⟨hN1, hN2, dupU_not_injective.2, fun h => ?_⟩
  cases h (fun d => d = none ∨ d = some .u)
      ⟨none, some .u, Or.inl rfl, Or.inr rfl, dupU_not_injective.2⟩
      (fun d hd => by
        cases hd with
        | inl e => rw [e]; exact hN1
        | inr e => rw [e]; exact hN2) with
  | intro X hX =>
    cases hX with
    | intro X' h1 =>
      cases h1 with
      | intro Y' h2 =>
        have hY : Y' .u := (h2.2.2 none).mp (Or.inl rfl)
        exact (h2.1.2.2 .u hY).2 rfl

-- ============================================================
-- 73. TABLA `#print axioms` v3.8 (Lean 4.36.0, teoremas de §67–§72)
-- ============================================================
--   distDownCont_of_distDown                 CONSTRUCTIVO (0 axiomas)
--   reach_snoc                               CONSTRUCTIVO (0 axiomas)
--   reach_unsnoc                             CONSTRUCTIVO (0 axiomas)
--   stableFrom_iff_unlimited                 CONSTRUCTIVO (0 axiomas)
--   necEx_of_stable                          CONSTRUCTIVO (0 axiomas)
--   necNec_of_stable                         CONSTRUCTIVO (0 axiomas)
--   clarkeR_of_absNec                        CONSTRUCTIVO (0 axiomas)
--   clarkeR_of_trans                         CONSTRUCTIVO (0 axiomas)
--   necEx_of_C                               CLÁSICO (propext, Classical.choice, Quot.sound)
--   necExC_of_necEx                          CONSTRUCTIVO (0 axiomas)
--   primitivesC_of_primitives                CLÁSICO (propext, Classical.choice, Quot.sound)
--   first_ground_theorem_dn                  CONSTRUCTIVO (0 axiomas)
--   first_ground_theorem                     CLÁSICO (propext, Classical.choice, Quot.sound)
--   first_ground_theorem_v37                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   first_ground_theorem_naturalist          CLÁSICO (propext, Classical.choice, Quot.sound)
--   distDownCont_iff_soleSource              [propext, Quot.sound] (no clásico)
--   a3_cost                                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   a2_cost                                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   st_cost                                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   st_cost_thin                             CLÁSICO (propext, Classical.choice, Quot.sound)
--   gdg_cost                                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   nb_cost                                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   dd_cost                                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   cl_cost                                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   dic_cost                                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   ch_cost                                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   first_ground_disjunctive                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   e3_only_u                                CONSTRUCTIVO (0 axiomas)
--   m3_gdg                                   CONSTRUCTIVO (0 axiomas)
--   m3_distDownCont                          CONSTRUCTIVO (0 axiomas)
--   m3_clarkeR                               CONSTRUCTIVO (0 axiomas)
--   m3_dichotomy                             CONSTRUCTIVO (0 axiomas)
--   m3_primitives                            CONSTRUCTIVO (0 axiomas)
--   first_ground_premises_consistent         CLÁSICO (propext, Classical.choice, Quot.sound)
--   fg_mut_A3                                CONSTRUCTIVO (0 axiomas)
--   fg_mut_A2                                CONSTRUCTIVO (0 axiomas)
--   fg_mut_ST                                CONSTRUCTIVO (0 axiomas)
--   dk_only_u                                CONSTRUCTIVO (0 axiomas)
--   mgd_not_cont_u                           CONSTRUCTIVO (0 axiomas)
--   fg_mut_GDG                               CONSTRUCTIVO (0 axiomas)
--   mnb_cont_c                               CONSTRUCTIVO (0 axiomas)
--   fg_mut_NoBrute                           CONSTRUCTIVO (0 axiomas)
--   mdd_cont_iff                             CONSTRUCTIVO (0 axiomas)
--   mdd_only_u                               CONSTRUCTIVO (0 axiomas)
--   fg_mut_DistDown                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   mq_nec_u                                 [propext] (no clásico)
--   mq_cont_only_c                           [propext] (no clásico)
--   mq_only_u                                [propext] (no clásico)
--   fg_mut_Clarke                            [propext] (no clásico)
--   fg_mut_Dichotomy                         CLÁSICO (propext, Classical.choice, Quot.sound)
--   fg_mut_ChanceST                          CONSTRUCTIVO (0 axiomas)
--   fg_mutant_table                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   pmorS_cont                               CONSTRUCTIVO (0 axiomas)
--   pmorS_transfer_ground                    CLÁSICO (propext, Classical.choice, Quot.sound)
--   dupU_not_injective                       CONSTRUCTIVO (0 axiomas)
--   m3dup_ground                             CLÁSICO (propext, Classical.choice, Quot.sound)
--   m3dup_breaks_uniqueness                  CONSTRUCTIVO (0 axiomas)
-- Ningún axioma propio; ningún sorry. `first_ground_theorem_dn` no usa axiomas;
-- `first_ground_theorem` es clásico sólo por el puente NecEx¬¬ → NecEx
-- (`primitivesC_of_primitives`) y por `uniqueNec_of_noBrute`.

-- ############################################################
-- v3.9 — CRÍTICA INTERNA: compromisos naturalistas explícitos
-- ############################################################

-- ============================================================
-- 74. COMPROMISOS NATURALISTAS (cada uno afirmado explícitamente por
--     naturalistas; fuentes en ABSTRACT_v3_9.md)
-- ============================================================
--  nNoSelf     (A3) nada se fundamenta a sí mismo; el fundamento existe y
--              es distinto de lo fundado (teoría estándar del grounding).
--  nManifold   lo físico depende existencialmente de la variedad/estado st.
--  nPhysical   st existe y es contingente por un principio naturalista
--              (composición, acoplamiento, fija constantes/condiciones,
--              dictum de Hume). Carroll: "at least some properties of our
--              particular universe are ultimately contingent".
--  nDependence (GDG) lo fundado no existe sin su fundamento (fisicalismo
--              no reductivo: lo especial está "grounded in" lo físico).
--  nChance     el azar objetivo tiene portador físico (Papineau: las
--              chances están "fully fixed by prior physical circumstances").
-- NO incluido: A2 (cierre explicativo de la totalidad contingente). Carroll
-- y Oppy lo NIEGAN explícitamente ("the universe can just be").
structure NaturalistCommitments (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) : Prop where
  nNoSelf : M.AxA3
  nManifold : STDependsOn M w0 ST st
  nPhysical : M.E w0 st ∧ NatPrinciple M w0 st
  nDependence : GDG M w0
  nChance : ChanceNeedsST M w0 ST Chancy

theorem natP_of_cont (M : Model) (w0 : M.W) (s : M.D) (h : M.Cont w0 s) : NatPrinciple M w0 s :=
  Or.inr (Or.inr (Or.inl ((fixes_iff_cont M w0 s h.1).mpr h)))

theorem nc_stprem (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (N : NaturalistCommitments M w0 ST st Chancy) :
    STPrem M w0 ST st :=
  ⟨N.nManifold, natPrinciple_cont M w0 st N.nPhysical.1 N.nPhysical.2⟩

theorem nc_of_parts (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (hA3 : M.AxA3) (hST : STPrem M w0 ST st)
    (hG : GDG M w0) (hCh : ChanceNeedsST M w0 ST Chancy) :
    NaturalistCommitments M w0 ST st Chancy :=
  ⟨hA3, hST.1, ⟨hST.2.1, natP_of_cont M w0 st hST.2⟩, hG, hCh⟩

-- Auditoría de P1–P9 frente a los compromisos:
--  P1 = nNoSelf; P3 se DERIVA (`nc_stprem`); P4 = nDependence; P9 = nChance.
--  P2 (A2) NO se deriva: contramodelo `nat_mut_A2` (hecho bruto de Carroll).
--  P5, P6, P7, P8 NO se derivan ni siquiera con A2: `nat_outside_table`.

-- Fragmento que se demuestra: fundamento necesario, no físico, no causado por
-- nada contingente ni físico, con poder indeterminista que NO es azar físico.
def NaturalGround (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy : (M.D → Prop) → Prop) : Prop :=
  ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ z, X z) ∧
    (∀ z, X z → M.NecEx w0 z ∧ ¬ ST w0 z ∧
      ∀ Z, M.G w0 Z (fun y => y = z) → ∀ x, Z x → M.NecEx w0 x ∧ ¬ ST w0 x) ∧
    M.IndeterministicPower w0 X (M.Cont w0) ∧ ¬ Chancy X ∧ ¬ M.NecessitatingGrounding w0

def NaturalGroundC (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy : (M.D → Prop) → Prop) : Prop :=
  ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ z, X z) ∧
    (∀ z, X z → M.NecExConstructive w0 z ∧ ¬ ST w0 z ∧
      ∀ Z, M.G w0 Z (fun y => y = z) → ∀ x, Z x → M.NecExConstructive w0 x ∧ ¬ ST w0 x) ∧
    ¬ Chancy X ∧
    ∃ v, M.R w0 v ∧ ¬ M.JointEx v (M.Cont w0) ∧ ∀ x, X x → ¬ ¬ M.E v x

-- ============================================================
-- 75. TEOREMA DE AUTOCONTRADICCIÓN (condicional a A2)
-- ============================================================
theorem natural_ground_dn (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (N : NaturalistCommitments M w0 ST st Chancy)
    (hA2 : M.AxA2 w0) : NaturalGroundC M w0 ST Chancy := by
  have hST := nc_stprem M w0 ST st Chancy N
  have ax : M.CoreAxioms w0 := ⟨⟨st, hST.2⟩, hA2, N.nNoSelf⟩
  have hSC := st_implies_cont_derived M w0 ST st hST.1 hST.2
  have nSTc : ∀ x, M.NecExConstructive w0 x → ¬ ST w0 x := fun x hx hs =>
    match (hSC x hs).2 with
    | ⟨v, hv, hn⟩ => hx.2 v hv hn
  cases Model.theorem1a_constructive_ground M w0 ax with
  | intro X h0 =>
    have hMem : ∀ z, X z → M.NecExConstructive w0 z ∧ ¬ ST w0 z ∧
        ∀ Z, M.G w0 Z (fun y => y = z) → ∀ x, Z x → M.NecExConstructive w0 x ∧ ¬ ST w0 x := by
      intro z hz
      have hNz := h0.2.2.1 z hz
      refine ⟨hNz, nSTc z hNz, fun Z hZ x hx => ?_⟩
      have hNx : M.NecExConstructive w0 x :=
        ⟨(N.nNoSelf w0 Z _ hZ).2.1 x hx, fun v hv hn => hNz.2 v hv (fun hEz =>
          hn (N.nDependence Z _ hZ v hv (fun y hy => by rw [hy]; exact hEz) x hx))⟩
      exact ⟨hNx, nSTc x hNx⟩
    have hCst := hST.2
    cases hCst.2 with
    | intro v hv =>
      refine ⟨X, h0.1, h0.2.1, hMem, fun hc => ?_, v, hv.1, fun hJ => hv.2 (hJ st hCst),
        fun x hx => (h0.2.2.1 x hx).2 v hv.1⟩
      cases N.nChance X hc with
      | intro x hx => exact (hMem x hx.1).2.1 hx.2

-- Versión constructiva: 0 axiomas.
theorem atheist_self_contradiction_dn (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (N : NaturalistCommitments M w0 ST st Chancy)
    (hA2 : M.AxA2 w0) (hDeny : ¬ NaturalGroundC M w0 ST Chancy) : False :=
  hDeny (natural_ground_dn M w0 ST st Chancy N hA2)

theorem natural_ground (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (N : NaturalistCommitments M w0 ST st Chancy)
    (hA2 : M.AxA2 w0) : NaturalGround M w0 ST Chancy := by
  have hST := nc_stprem M w0 ST st Chancy N
  have ax : M.CoreAxioms w0 := ⟨⟨st, hST.2⟩, hA2, N.nNoSelf⟩
  have hSC := st_implies_cont_derived M w0 ST st hST.1 hST.2
  have nST : ∀ x, M.NecEx w0 x → ¬ ST w0 x := fun x hn hs => necEx_not_cont M w0 x hn (hSC x hs)
  have hNoCGN := noCGN_of_GDG M w0 N.nNoSelf N.nDependence
  cases Model.theorem2c_indeterministic_power M w0 ax with
  | intro X hX =>
    have hMem : ∀ z, X z → M.NecEx w0 z ∧ ¬ ST w0 z ∧
        ∀ Z, M.G w0 Z (fun y => y = z) → ∀ x, Z x → M.NecEx w0 x ∧ ¬ ST w0 x := by
      intro z hz
      refine ⟨hX.2 z hz, nST z (hX.2 z hz), fun Z hZ x hx => ?_⟩
      have hNx := hNoCGN Z _ hZ (fun y hy => by rw [hy]; exact hX.2 z hz) x hx
      exact ⟨hNx, nST x hNx⟩
    refine ⟨X, hX.1.1, (N.nNoSelf w0 X _ hX.1.1).1, hMem, hX.1, fun hc => ?_,
      Model.theorem2a_no_necessitating_grounding M w0 ax⟩
    cases N.nChance X hc with
    | intro x hx => exact (hMem x hx.1).2.1 hx.2

-- TEOREMA PRINCIPAL: el naturalista que afirma sus compromisos Y el cierre
-- explicativo de lo contingente (A2) se contradice si niega el fundamento.
theorem atheist_self_contradiction (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (N : NaturalistCommitments M w0 ST st Chancy)
    (hA2 : M.AxA2 w0) (hDeny : ¬ NaturalGround M w0 ST Chancy) : False :=
  hDeny (natural_ground M w0 ST st Chancy N hA2)

-- Versión completa (perfil de v3.8): requiere además P5–P8, que NO son
-- compromisos naturalistas.
theorem atheist_full_contradiction (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (N : NaturalistCommitments M w0 ST st Chancy)
    (hA2 : M.AxA2 w0) (hNB : M.NoBruteNecessaryMultiplicity w0) (hDD : DistDownCont M w0)
    (hCl : ClarkeR M w0) (hDic : Dichotomy M w0 Chancy Agential)
    (hDeny : ¬ ∃ z, FirstGround M w0 ST Chancy Agential z ∧
      ∀ v, FirstGround M w0 ST Chancy Agential v → v = z) : False :=
  hDeny (first_ground_theorem M w0 ST st Chancy Agential
    ⟨N.nNoSelf, hA2, nc_stprem M w0 ST st Chancy N, N.nDependence, hNB, hDD, hCl, hDic, N.nChance⟩)

-- ============================================================
-- 76. CIERRE CAUSAL DE LO FÍSICO (Papineau) + A2 ⇒ INCONSISTENCIA
-- ============================================================
-- "anything that makes a difference to the physical realm must itself be physical"
def PhysicalClosure (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop :=
  ∀ X Y, M.G w0 X Y → (∃ y, Y y ∧ ST w0 y) → ∃ x, X x ∧ ST w0 x

-- 0 axiomas: compromisos + cierre causal + A2 + existe algo físico ⊢ ⊥.
theorem naturalist_closure_inconsistent (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (st : M.D) (Chancy : (M.D → Prop) → Prop) (N : NaturalistCommitments M w0 ST st Chancy)
    (hA2 : M.AxA2 w0) (hCl : PhysicalClosure M w0 ST) (hPhys : ∃ x, ST w0 x) : False := by
  have hST := nc_stprem M w0 ST st Chancy N
  have hSC := st_implies_cont_derived M w0 ST st hST.1 hST.2
  cases hA2 (M.Cont w0) ⟨st, hST.2⟩ (fun _ h => h) with
  | intro X hX =>
    cases hPhys with
    | intro p hp =>
      cases hCl X _ hX ⟨p, hSC p hp, hp⟩ with
      | intro x hx => exact (N.nNoSelf w0 X _ hX).2.2.2 x hx.1 (hSC x hx.2)

-- ============================================================
-- 77. NO VACUIDAD: consistencia de los compromisos
-- ============================================================
theorem m3_nc : NaturalistCommitments M3 .w0 ST_a .a ChM3 :=
  nc_of_parts M3 .w0 ST_a .a ChM3 m3_core.A3 m3_stprem_a m3_gdg (fun _ h => h)

-- (a) Compromisos + A2 son satisfacibles (la contradicción no es vacua), en un
-- modelo con algo físico y dos contingentes.
theorem naturalist_commitments_consistent :
    NaturalistCommitments M3 .w0 ST_a .a ChM3 ∧ M3.AxA2 .w0 ∧ (∃ x, ST_a .w0 x) ∧
    (∃ x y, M3.Cont .w0 x ∧ M3.Cont .w0 y ∧ x ≠ y) ∧ NaturalGround M3 .w0 ST_a ChM3 :=
  ⟨m3_nc, m3_core.A2, ⟨.a, rfl⟩, first_ground_premises_consistent.2.1,
   natural_ground M3 .w0 ST_a .a ChM3 m3_nc m3_core.A2⟩

-- (b) Compromisos + cierre causal SIN A2: consistentes, y SIN fundamento
-- (posición de Carroll/Oppy: la totalidad contingente es un hecho bruto).
theorem naturalist_brute_fact_consistent :
    NaturalistCommitments MA2 .w0 ST_a .a ChM3 ∧ PhysicalClosure MA2 .w0 ST_a ∧
    (∃ x, ST_a .w0 x) ∧ ¬ MA2.AxA2 .w0 ∧ ¬ NaturalGround MA2 .w0 ST_a ChM3 :=
  ⟨nc_of_parts MA2 .w0 ST_a .a ChM3 fg_mut_A2.1 fg_mut_A2.2.2.1 fg_mut_A2.2.2.2.1 (fun _ h => h),
   fun _ _ h => h.elim, ⟨.a, rfl⟩, fg_mut_A2.2.1, fun ⟨_, h, _⟩ => h⟩

-- (c) Compromisos + A2 SIN cierre causal: consistentes (M3). Luego la
-- inconsistencia de §76 necesita exactamente A2 y el cierre.
theorem m3_not_closure : ¬ PhysicalClosure M3 .w0 ST_a := by
  intro h
  cases h (fun x => x = .u) (fun y => y = .a) ⟨fun _ => Iff.rfl, ⟨.a, rfl⟩,
      fun y hy => by rw [hy]; exact ⟨trivial, fun e => D3.noConfusion e⟩⟩ ⟨.a, rfl, rfl⟩ with
  | intro x hx =>
    have e1 : x = .u := hx.1
    have e2 : x = .a := hx.2
    rw [e1] at e2
    cases e2

-- ============================================================
-- 78. TABLA DE MUTANTES: cada compromiso (y A2) es necesario
-- ============================================================
-- (1) sin nNoSelf: universo autofundado.
def MSelf : Model where
  W := W3
  R := fun _ _ => True
  D := D3
  E := E3
  G := fun _ X Y => (∀ x, X x ↔ Y x) ∧ ∃ y, Y y

theorem nat_mut_NoSelf :
    ¬ MSelf.AxA3 ∧ STDependsOn MSelf .w0 ST_a .a ∧ (MSelf.E .w0 .a ∧ NatPrinciple MSelf .w0 .a) ∧
    GDG MSelf .w0 ∧ ChanceNeedsST MSelf .w0 ST_a ChM3 ∧ MSelf.AxA2 .w0 ∧
    ¬ NaturalGround MSelf .w0 ST_a ChM3 := by
  have hCa : MSelf.Cont .w0 .a := ⟨trivial, .w2, trivial, fun h => h⟩
  refine ⟨fun h => (h .w0 (fun x => x = .a) (fun x => x = .a) ⟨fun _ => Iff.rfl, .a, rfl⟩).2.2.2
      .a rfl rfl,
    fun x hx => by rw [show x = .a from hx]; exact ⟨trivial, fun _ h => h⟩,
    ⟨trivial, natP_of_cont MSelf .w0 .a hCa⟩,
    fun X Y hG _ _ hY x hx => hY x ((hG.1 x).mp hx), fun _ h => h,
    fun Y hNE _ => ⟨Y, fun _ => Iff.rfl, hNE⟩, ?_⟩
  intro h
  cases h with
  | intro X hX =>
    cases hX.2.1 with
    | intro z hz =>
      exact necEx_not_cont MSelf .w0 z (hX.2.2.1 z hz).1 ((hX.1.1 z).mp hz)

-- (2) sin A2: hecho bruto (ya en `naturalist_brute_fact_consistent`).
theorem nat_mut_A2 :
    NaturalistCommitments MA2 .w0 ST_a .a ChM3 ∧ ¬ MA2.AxA2 .w0 ∧
    ¬ NaturalGround MA2 .w0 ST_a ChM3 :=
  ⟨naturalist_brute_fact_consistent.1, fg_mut_A2.2.1, naturalist_brute_fact_consistent.2.2.2.2⟩

-- (3) sin nManifold: lo físico incluye algo que no depende de st.
theorem nat_mut_Manifold :
    M3.AxA3 ∧ ¬ STDependsOn M3 .w0 ST_m3 .a ∧ (M3.E .w0 .a ∧ NatPrinciple M3 .w0 .a) ∧
    GDG M3 .w0 ∧ ChanceNeedsST M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) ∧ M3.AxA2 .w0 ∧
    ¬ NaturalGround M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) := by
  refine ⟨m3_core.A3, fun h => (h .u rfl).2 .w2 trivial,
    ⟨trivial, natP_of_cont M3 .w0 .a ⟨trivial, .w2, trivial, fun h => h⟩⟩,
    m3_gdg, fun _ h => h, m3_core.A2, ?_⟩
  intro h
  cases h with
  | intro X hX =>
    cases hX.2.1 with
    | intro z hz => exact (hX.2.2.1 z hz).2.1 ((hX.1.1 z).mp hz)

-- (4) sin nPhysical: el estado físico es NECESARIO (rama de Oppy).
theorem nat_mut_Physical :
    M3.AxA3 ∧ STDependsOn M3 .w0 ST_m3 .u ∧ ¬ (M3.E .w0 .u ∧ NatPrinciple M3 .w0 .u) ∧
    GDG M3 .w0 ∧ ChanceNeedsST M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) ∧ M3.AxA2 .w0 ∧
    ¬ NaturalGround M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) := by
  refine ⟨m3_core.A3, fun x hx => by rw [show x = .u from hx]; exact ⟨trivial, fun _ h => h⟩,
    fun h => necEx_not_cont M3 .w0 .u ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
      (natPrinciple_cont M3 .w0 .u h.1 h.2),
    m3_gdg, fun _ h => h, m3_core.A2, ?_⟩
  intro h
  cases h with
  | intro X hX =>
    cases hX.2.1 with
    | intro z hz => exact (hX.2.2.1 z hz).2.1 ((hX.1.1 z).mp hz)

-- (5) sin nDependence: un contingente fundamenta al necesario.
theorem nat_mut_Dependence :
    MGd.AxA3 ∧ STDependsOn MGd .w0 ST_c .c ∧ (MGd.E .w0 .c ∧ NatPrinciple MGd .w0 .c) ∧
    ¬ GDG MGd .w0 ∧ ChanceNeedsST MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x) ∧
    MGd.AxA2 .w0 ∧ ¬ NaturalGround MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x) := by
  have T := fg_mut_GDG
  refine ⟨T.1, T.2.2.1.1, ⟨trivial, natP_of_cont MGd .w0 .c T.2.2.1.2⟩, T.2.2.2.1,
    fun _ h => h, T.2.1, ?_⟩
  intro h
  cases h with
  | intro X hX =>
    cases hX.2.1 with
    | intro z hz =>
      have hNz := (hX.2.2.1 z hz).1
      have e : z = .u := dk_only_u z (fun v => hNz.2 v trivial)
      subst e
      exact ((hX.2.2.1 _ hz).2.2 (fun x => x = .k)
        ⟨rfl, Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩ .k rfl).1.2 .w1 trivial

-- (6) sin nChance: azar sin portador físico.
theorem nat_mut_Chance :
    M3.AxA3 ∧ STDependsOn M3 .w0 ST_a .a ∧ (M3.E .w0 .a ∧ NatPrinciple M3 .w0 .a) ∧
    GDG M3 .w0 ∧ ¬ ChanceNeedsST M3 .w0 ST_a (fun _ => True) ∧ M3.AxA2 .w0 ∧
    ¬ NaturalGround M3 .w0 ST_a (fun _ => True) :=
  ⟨m3_core.A3, m3_nc.nManifold, m3_nc.nPhysical, m3_gdg,
   agency_needs_chance_premise.2.2.2.2.2, m3_core.A2, fun ⟨_, h⟩ => h.2.2.2.2.1 trivial⟩

theorem nat_mutant_table :
    (¬ MSelf.AxA3 ∧ ¬ NaturalGround MSelf .w0 ST_a ChM3) ∧
    (¬ MA2.AxA2 .w0 ∧ ¬ NaturalGround MA2 .w0 ST_a ChM3) ∧
    (¬ STDependsOn M3 .w0 ST_m3 .a ∧
      ¬ NaturalGround M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x)) ∧
    (¬ (M3.E .w0 .u ∧ NatPrinciple M3 .w0 .u) ∧
      ¬ NaturalGround M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x)) ∧
    (¬ GDG MGd .w0 ∧ ¬ NaturalGround MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x)) ∧
    (¬ ChanceNeedsST M3 .w0 ST_a (fun _ => True) ∧ ¬ NaturalGround M3 .w0 ST_a (fun _ => True)) :=
  ⟨⟨nat_mut_NoSelf.1, nat_mut_NoSelf.2.2.2.2.2.2⟩,
   ⟨nat_mut_A2.2.1, nat_mut_A2.2.2⟩,
   ⟨nat_mut_Manifold.2.1, nat_mut_Manifold.2.2.2.2.2.2⟩,
   ⟨nat_mut_Physical.2.2.1, nat_mut_Physical.2.2.2.2.2.2⟩,
   ⟨nat_mut_Dependence.2.2.2.1, nat_mut_Dependence.2.2.2.2.2.2⟩,
   ⟨nat_mut_Chance.2.2.2.2.1, nat_mut_Chance.2.2.2.2.2.2⟩⟩

-- ============================================================
-- 79. LO QUE QUEDA FUERA DEL NATURALISMO: P5–P8 no se derivan de los
--     compromisos NI SIQUIERA con A2 (y sin ellos no hay perfil completo)
-- ============================================================
theorem nat_outside_table :
    (NaturalistCommitments MNb .w0 ST_c2 .c (fun X => ∃ x, X x ∧ ST_c2 .w0 x) ∧ MNb.AxA2 .w0 ∧
      ¬ MNb.NoBruteNecessaryMultiplicity .w0 ∧
      ¬ ∃ z, FirstGround MNb .w0 ST_c2 (fun X => ∃ x, X x ∧ ST_c2 .w0 x) (fun X => X .u1) z) ∧
    (NaturalistCommitments MDd .w0 ST_a .a ChM3 ∧ MDd.AxA2 .w0 ∧ ¬ DistDownCont MDd .w0 ∧
      ¬ ∃ z, FirstGround MDd .w0 ST_a ChM3 AgM3 z) ∧
    (NaturalistCommitments MQ .q0 ST_q .c (fun X => ∃ x, X x ∧ ST_q .q0 x) ∧ MQ.AxA2 .q0 ∧
      ¬ ClarkeR MQ .q0 ∧
      ¬ ∃ z, FirstGround MQ .q0 ST_q (fun X => ∃ x, X x ∧ ST_q .q0 x) (fun X => X .u) z) ∧
    (NaturalistCommitments M3 .w0 ST_a .a (fun _ => False) ∧ M3.AxA2 .w0 ∧
      ¬ Dichotomy M3 .w0 (fun _ => False) (fun _ => False) ∧
      ¬ ∃ z, FirstGround M3 .w0 ST_a (fun _ => False) (fun _ => False) z) := by
  have A := fg_mut_NoBrute
  have B := fg_mut_DistDown
  have C := fg_mut_Clarke
  have D := fg_mut_Dichotomy
  exact ⟨⟨nc_of_parts _ _ _ _ _ A.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2.2.2.2.2.1, A.2.1,
      A.2.2.2.2.1, A.2.2.2.2.2.2.2.2.2⟩,
    ⟨nc_of_parts _ _ _ _ _ B.1 B.2.2.1 B.2.2.2.1 B.2.2.2.2.2.2.2.2.1, B.2.1,
      B.2.2.2.2.2.1, B.2.2.2.2.2.2.2.2.2⟩,
    ⟨nc_of_parts _ _ _ _ _ C.1 C.2.2.1 C.2.2.2.1 C.2.2.2.2.2.2.2.2.1, C.2.1,
      C.2.2.2.2.2.2.1, C.2.2.2.2.2.2.2.2.2⟩,
    ⟨nc_of_parts _ _ _ _ _ D.1 D.2.2.1 D.2.2.2.1 D.2.2.2.2.2.2.2.2.1, D.2.1,
      D.2.2.2.2.2.2.2.1, D.2.2.2.2.2.2.2.2.2⟩⟩

-- ============================================================
-- 80. TABLA `#print axioms` v3.9 (Lean 4.36.0, teoremas de §74–§79)
-- ============================================================
--   natP_of_cont                             CONSTRUCTIVO (0 axiomas)
--   nc_stprem                                CONSTRUCTIVO (0 axiomas)
--   nc_of_parts                              CONSTRUCTIVO (0 axiomas)
--   natural_ground_dn                        CONSTRUCTIVO (0 axiomas)
--   atheist_self_contradiction_dn            CONSTRUCTIVO (0 axiomas)
--   natural_ground                           CLÁSICO (propext, Classical.choice, Quot.sound)
--   atheist_self_contradiction               CLÁSICO (propext, Classical.choice, Quot.sound)
--   atheist_full_contradiction               CLÁSICO (propext, Classical.choice, Quot.sound)
--   naturalist_closure_inconsistent          CONSTRUCTIVO (0 axiomas)
--   m3_nc                                    CONSTRUCTIVO (0 axiomas)
--   naturalist_commitments_consistent        CLÁSICO (propext, Classical.choice, Quot.sound)
--   naturalist_brute_fact_consistent         CONSTRUCTIVO (0 axiomas)
--   m3_not_closure                           CONSTRUCTIVO (0 axiomas)
--   nat_mut_NoSelf                           CONSTRUCTIVO (0 axiomas)
--   nat_mut_A2                               CONSTRUCTIVO (0 axiomas)
--   nat_mut_Manifold                         CONSTRUCTIVO (0 axiomas)
--   nat_mut_Physical                         CONSTRUCTIVO (0 axiomas)
--   nat_mut_Dependence                       CONSTRUCTIVO (0 axiomas)
--   nat_mut_Chance                           CONSTRUCTIVO (0 axiomas)
--   nat_mutant_table                         CONSTRUCTIVO (0 axiomas)
--   nat_outside_table                        CLÁSICO (propext, Classical.choice, Quot.sound)
-- Ningún axioma propio; ningún sorry.

-- ############################################################
-- v3.10 — CINCO PISOS: honestidad de etiquetas, poder contrafáctico,
-- omnisciencia estratificada, bondad (premisa axiológica explícita)
-- ############################################################
-- REGLA DE ORO 1 (etiquetas): en v3.7–v3.9 el predicado `Omnipotent` sólo decía
-- "fuente única de lo contingente ACTUAL". En v3.10 se renombró a `SoleSource`
-- (y `OmniPart` → `SourcePart`, `ModalOmni` → `ModalSourcePart`, con sus
-- teoremas). `Omnipotent` queda reservado para la noción contrafáctica de §81.

-- ============================================================
-- 81. PISO 2: PODER CONTRAFÁCTICO (restringido a lo posible)
-- ============================================================
-- Estado posible: vale en el mundo actual o en uno accesible.
def PossibleSt (M : Model) (w0 : M.W) (p : M.W → Prop) : Prop := p w0 ∨ ∃ v, M.R w0 v ∧ p v

-- u puede producir p: hay una manera posible de ser las cosas en la que p vale,
-- u existe y TODO lo contingente de esa manera está fundado sólo en u.
def CanBring (M : Model) (w0 : M.W) (u : M.D) (p : M.W → Prop) : Prop :=
  ∃ v, (v = w0 ∨ M.R w0 v) ∧ p v ∧ M.E v u ∧ SoleSource M v u

-- Omnipotencia contrafáctica: todo estado POSIBLE está en el poder de u.
def Omnipotent (M : Model) (w0 : M.W) (u : M.D) : Prop :=
  ∀ p, PossibleSt M w0 p → CanBring M w0 u p

-- Premisa puente mínima (plenitud modal / "cero límites arbitrarios"): en todo
-- mundo posible rige la fundamentación de lo contingente (A2), su distribución
-- descendente, y todo miembro de un fundamento es un necesario del mundo actual.
def ModalPlenitude (M : Model) (w0 : M.W) : Prop :=
  ∀ v, M.R w0 v → M.AxA2 v ∧ DistDownCont M v ∧ ∀ x, GM M v x → M.NecEx w0 x

-- 0 axiomas.
theorem soleSource_at (M : Model) (v : M.W) (u : M.D) (hA3 : M.AxA3) (hA2 : M.AxA2 v)
    (hDD : DistDownCont M v) (hGM : ∀ x, GM M v x → x = u) : SoleSource M v u := by
  intro Y hY hAll
  have hC : ∃ y, M.Cont v y := match hY with | ⟨y, hy⟩ => ⟨y, hAll y hy⟩
  cases hA2 (M.Cont v) hC (fun _ h => h) with
  | intro X0 hX0 =>
    refine ⟨X0, hDD X0 Y hX0 hY hAll, fun x => ⟨fun hx => hGM x ⟨X0, hX0, hx⟩, fun e => ?_⟩⟩
    cases (hA3 v X0 _ hX0).1 with
    | intro z hz =>
      have ez : z = u := hGM z ⟨X0, hX0, hz⟩
      rw [e, ← ez]
      exact hz

-- SUFICIENCIA (0 axiomas).
theorem omnipotent_of_plenitude (M : Model) (w0 : M.W) (u : M.D) (hA3 : M.AxA3)
    (hS0 : SoleSource M w0 u) (hE0 : M.E w0 u) (hN : ∀ v, M.R w0 v → M.E v u)
    (hUq : ∀ x, M.NecExConstructive w0 x → x = u) (hPl : ModalPlenitude M w0) :
    Omnipotent M w0 u := by
  intro p hp
  cases hp with
  | inl h => exact ⟨w0, Or.inl rfl, h, hE0, hS0⟩
  | inr h =>
    cases h with
    | intro v hv =>
      have hP := hPl v hv.1
      exact ⟨v, Or.inr hv.1, hv.2, hN v hv.1, soleSource_at M v u hA3 hP.1 hP.2.1
        (fun x hx => hUq x (necExC_of_necEx M w0 x (hP.2.2 x hx)))⟩

-- NECESIDAD de la parte central: la omnipotencia IMPLICA A2 en todo mundo
-- accesible (0 axiomas). La plenitud no puede debilitarse en ese componente.
theorem omnipotent_needs_modal_A2 (M : Model) (w0 : M.W) (u : M.D) (h : Omnipotent M w0 u) :
    ∀ v, M.R w0 v → M.AxA2 v := by
  intro v hv Y hNE hAll
  cases h (fun w => w = v) (Or.inr ⟨v, hv, rfl⟩) with
  | intro v' hv' =>
    have e : v' = v := hv'.2.1
    have hS := hv'.2.2.2
    rw [e] at hS
    cases hS Y hNE hAll with
    | intro X hX => exact ⟨X, hX.1⟩

-- Coste de negar la plenitud.
def CostPlen (M : Model) (w0 : M.W) : Prop :=
  ∃ v, M.R w0 v ∧ (¬ M.AxA2 v ∨ ¬ DistDownCont M v ∨ ∃ x, GM M v x ∧ ¬ M.NecEx w0 x)

theorem plen_cost (M : Model) (w0 : M.W) (h : ¬ ModalPlenitude M w0) : CostPlen M w0 :=
  Classical.byContradiction fun hc => h fun v hv =>
    ⟨Classical.byContradiction fun h1 => hc ⟨v, hv, Or.inl h1⟩,
     Classical.byContradiction fun h2 => hc ⟨v, hv, Or.inr (Or.inl h2)⟩,
     fun x hx => Classical.byContradiction fun h3 => hc ⟨v, hv, Or.inr (Or.inr ⟨x, hx, h3⟩)⟩⟩

-- Piso 2 completo: P1–P9 + plenitud ⇒ fundamento único omnipotente.
theorem power_floor (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (P : PrimitivesC M w0 ST st Chancy Agential)
    (hPl : ModalPlenitude M w0) :
    ∃ u, FirstGround M w0 ST Chancy Agential u ∧ Omnipotent M w0 u := by
  cases first_ground_theorem_dn M w0 ST st Chancy Agential P with
  | intro u hu =>
    exact ⟨u, hu.1, omnipotent_of_plenitude M w0 u P.p1 hu.1.2.2.2.2.2.2.1 hu.1.1.1
      (fun v hv => (hu.1.2.1 v hv).1)
      (fun x hx => P.p5 x u hx (necExC_of_necEx M w0 u hu.1.1)) hPl⟩

-- ---------- Contramodelo McEar: marco modal pobre ----------
-- Como M3, pero el fundamento sólo opera en w0: en w1 lo contingente queda sin fundar.
def MMcEar : Model where
  W := W3
  R := fun _ _ => True
  D := D3
  E := E3
  G := fun w X Y => w = .w0 ∧ M3.G w X Y

theorem mcear_primitives : Primitives MMcEar .w0 ST_a .a ChM3 AgM3 := by
  refine ⟨?_, fun Y hNE hAll => match m3_core.A2 Y hNE hAll with | ⟨X, h⟩ => ⟨X, rfl, h⟩,
    m3_stprem_a, fun X Y hG v hv hY => m3_gdg X Y hG.2 v hv hY, ?_,
    fun X Y0 hG hNE hAll => ⟨rfl, m3_distDownCont X Y0 hG.2 hNE hAll⟩,
    clarkeR_of_trans MMcEar .w0 (fun _ _ _ _ _ => trivial),
    fun _ hX => Or.inr ((hX.1.2.1 .u).mpr rfl), fun _ h => h⟩
  · intro w X Y hG
    cases hG with
    | intro hw h =>
      subst hw
      exact m3_core.A3 .w0 X Y h
  · intro Y h2 hN
    cases m3_all_layers.2.2.2.2 Y h2 hN with
    | intro X h => exact ⟨X, rfl, h⟩

theorem mcear_not_plenitude : ¬ ModalPlenitude MMcEar .w0 := by
  intro h
  cases (h .w1 trivial).1 (fun y => y = .a) ⟨.a, rfl⟩
      (fun y hy => by rw [hy]; exact ⟨trivial, .w2, trivial, fun h => h⟩) with
  | intro X hX => exact W3.noConfusion hX.1

-- McEar cumple los pisos 0–1 (perfil v3.8 completo) y NO es omnipotente.
theorem mcear_countermodel :
    (∃ z, FirstGround MMcEar .w0 ST_a ChM3 AgM3 z) ∧ ¬ ModalPlenitude MMcEar .w0 ∧
    ¬ ∃ z, FirstGround MMcEar .w0 ST_a ChM3 AgM3 z ∧ Omnipotent MMcEar .w0 z := by
  refine ⟨match first_ground_theorem _ _ _ _ _ _ mcear_primitives with
    | ⟨z, hz, _⟩ => ⟨z, hz⟩, mcear_not_plenitude, ?_⟩
  intro h
  cases h with
  | intro z hz =>
    cases omnipotent_needs_modal_A2 MMcEar .w0 z hz.2 .w1 trivial (fun y => y = .a) ⟨.a, rfl⟩
        (fun y hy => by rw [hy]; exact ⟨trivial, .w2, trivial, fun h => h⟩) with
    | intro X hX => exact W3.noConfusion hX.1

-- ---------- Contramodelo Demiurgo con tope de potencia N ----------
-- Mundos = ℕ; en el mundo w existe el contingente `some w`; `none` (el
-- fundamento) existe en todos. El fundamento sólo opera en mundos w ≤ N.
def EDemi : Nat → Option Nat → Prop
  | _, none => True
  | w, some n => n = w

def MDemi (N : Nat) : Model where
  W := Nat
  R := fun _ _ => True
  D := Option Nat
  E := EDemi
  G := fun w X Y => w ≤ N ∧ (∀ x, X x ↔ x = none) ∧ (∃ y, Y y) ∧ ∀ y, Y y → y = some w

def ST_d : Nat → Option Nat → Prop := fun _ x => x = some 0

theorem demi_cont (N w : Nat) (y : Option Nat) (h : (MDemi N).Cont w y) : y = some w := by
  cases y with
  | none => cases h.2 with | intro v hv => exact (hv.2 trivial).elim
  | some n =>
    have e : n = w := h.1
    rw [e]

theorem demi_only_none (N : Nat) (x : Option Nat) (h : (MDemi N).NecEx (0 : Nat) x) : x = none := by
  cases x with
  | none => rfl
  | some n =>
    have e0 : n = 0 := h.1
    have e1 : n = 1 := h.2 (1 : Nat) trivial
    rw [e0] at e1
    cases e1

theorem demi_primitives (N : Nat) :
    Primitives (MDemi N) (0 : Nat) ST_d (some 0) (fun X => ∃ x, X x ∧ ST_d (0 : Nat) x) (fun X => X none) := by
  refine ⟨?_, fun Y hNE hAll => ⟨fun x => x = none, Nat.zero_le N, fun _ => Iff.rfl, hNE,
      fun y hy => demi_cont N 0 y (hAll y hy)⟩,
    ⟨fun x hx => by rw [show x = some 0 from hx]; exact ⟨rfl, fun _ h => h⟩,
      rfl, (1 : Nat), trivial, fun h => by cases h⟩,
    ?_, ?_, fun X Y0 hG hNE hAll => ⟨hG.1, hG.2.1, hNE, fun y hy => demi_cont N 0 y (hAll y hy)⟩,
    clarkeR_of_trans (MDemi N) (0 : Nat) (fun _ _ _ _ _ => trivial),
    fun _ hX => Or.inr ((hX.1.2.1 none).mpr rfl), fun _ h => h⟩
  · intro w X Y hG
    refine ⟨⟨none, (hG.2.1 none).mpr rfl⟩, fun x hx => ?_, fun y hy => ?_, fun x hx hy => ?_⟩
    · rw [(hG.2.1 x).mp hx]
      exact trivial
    · rw [hG.2.2.2 y hy]
      exact (rfl : w = w)
    · have e1 := (hG.2.1 x).mp hx
      have e2 := hG.2.2.2 x hy
      rw [e1] at e2
      cases e2
  · intro X Y hG v _ _ x hx
    rw [(hG.2.1 x).mp hx]
    exact trivial
  · intro Y h2 hN
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h =>
        exfalso
        apply h.2.2
        rw [demi_only_none N y1 (hN y1 h.1), demi_only_none N y2 (hN y2 h.2.1)]

-- Tope de potencia: el fundamento es fuente única en todo mundo w ≤ N...
theorem demi_power_up_to_cap (N w : Nat) (hw : w ≤ N) : SoleSource (MDemi N) w none :=
  fun _ hNE hAll => ⟨fun x => x = none, ⟨hw, fun _ => Iff.rfl, hNE,
    fun y hy => demi_cont N w y (hAll y hy)⟩, fun _ => Iff.rfl⟩

-- ...y NO puede producir el estado posible "w = N+1".
theorem demi_capped (N : Nat) : ¬ CanBring (MDemi N) (0 : Nat) none (fun w => w = N + 1) := by
  intro h
  cases h with
  | intro v hv =>
    have e : v = N + 1 := hv.2.1
    have hS := hv.2.2.2
    rw [e] at hS
    cases hS (fun y => y = some (N + 1)) ⟨_, rfl⟩
        (fun y hy => by
          rw [hy]
          exact ⟨rfl, (0 : Nat), trivial, fun h => Nat.succ_ne_zero N h⟩) with
    | intro X hX => exact Nat.not_succ_le_self N hX.1.1

theorem demiurge_countermodel (N : Nat) :
    Primitives (MDemi N) (0 : Nat) ST_d (some 0) (fun X => ∃ x, X x ∧ ST_d (0 : Nat) x) (fun X => X none) ∧
    ¬ ModalPlenitude (MDemi N) (0 : Nat) ∧
    (∀ w, w ≤ N → SoleSource (MDemi N) w none) ∧
    ¬ ∃ z, Omnipotent (MDemi N) (0 : Nat) z := by
  refine ⟨demi_primitives N, fun h => ?_, demi_power_up_to_cap N, fun h => ?_⟩
  · cases (h (N + 1 : Nat) trivial).1 (fun y => y = some (N + 1)) ⟨_, rfl⟩
        (fun y hy => by
          rw [hy]
          exact ⟨rfl, (0 : Nat), trivial, fun h => Nat.succ_ne_zero N h⟩) with
    | intro X hX => exact Nat.not_succ_le_self N hX.1
  · cases h with
    | intro z hz =>
      cases omnipotent_needs_modal_A2 (MDemi N) (0 : Nat) z hz (N + 1 : Nat) trivial
          (fun y => y = some (N + 1)) ⟨_, rfl⟩
          (fun y hy => by
            rw [hy]
            exact ⟨rfl, (0 : Nat), trivial, fun h => Nat.succ_ne_zero N h⟩) with
      | intro X hX => exact Nat.not_succ_le_self N hX.1

-- ============================================================
-- 82. PISO 3: OMNISCIENCIA ESTRATIFICADA (sin reificar verdades en D)
-- ============================================================
-- K w x p: "x conoce p en w", con p : W → Prop (tipo superior a D).
def Omniscient (M : Model) (K : M.W → M.D → (M.W → Prop) → Prop) (w0 : M.W) (u : M.D) : Prop :=
  ∀ p : M.W → Prop, p w0 → K w0 u p

def FactiveK (M : Model) (K : M.W → M.D → (M.W → Prop) → Prop) : Prop :=
  ∀ w x p, K w x p → p w

-- Puente mínimo (conocimiento práctico, Anscombe/Aquino): un agente conoce los
-- estados actuales que él produce.
def PracticalKnowledge (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Agential : (M.D → Prop) → Prop) : Prop :=
  ∀ X x p, Agential X → X x → p w0 → CanBring M w0 x p → K w0 x p

-- SUFICIENCIA (0 axiomas).
theorem omniscient_of_pk (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Agential : (M.D → Prop) → Prop) (u : M.D) (X : M.D → Prop) (hAg : Agential X) (hXu : X u)
    (hE : M.E w0 u) (hS : SoleSource M w0 u) (hPK : PracticalKnowledge M w0 K Agential) :
    Omniscient M K w0 u :=
  fun p hp => hPK X u p hAg hXu hp ⟨w0, Or.inl rfl, hp, hE, hS⟩

-- Con facticidad: conoce EXACTAMENTE las verdades.
theorem omniscient_exact (M : Model) (K : M.W → M.D → (M.W → Prop) → Prop) (w0 : M.W)
    (u : M.D) (hO : Omniscient M K w0 u) (hF : FactiveK M K) : ∀ p, K w0 u p ↔ p w0 :=
  fun p => ⟨hF w0 u p, hO p⟩

-- GRIM / CANTOR: no hay "conjunto de todas las verdades" reificado: ninguna
-- proposición codifica inyectivamente cada colección de proposiciones (0 axiomas).
theorem grim_no_set_of_all_truths (W : Type) (code : ((W → Prop) → Prop) → (W → Prop))
    (hinj : ∀ A B, code A = code B → A = B) : False :=
  cantor_no_reification (W → Prop) code hinj

def CostPK (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Agential : (M.D → Prop) → Prop) : Prop :=
  ∃ X x p, Agential X ∧ X x ∧ p w0 ∧ CanBring M w0 x p ∧ ¬ K w0 x p

theorem pk_cost (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Agential : (M.D → Prop) → Prop) (h : ¬ PracticalKnowledge M w0 K Agential) :
    CostPK M w0 K Agential :=
  Classical.byContradiction fun hc => h fun X x p hA hX hp hC =>
    Classical.byContradiction fun hn => hc ⟨X, x, p, hA, hX, hp, hC, hn⟩

-- ============================================================
-- 83. PISO 4: BONDAD (premisa axiológica EXPLÍCITA y negable)
-- ============================================================
-- Bad: axiología (parámetro); Wills w x p: x quiere/produce intencionalmente p.
def PerfectlyGood (M : Model) (w0 : M.W) (Bad : (M.W → Prop) → Prop)
    (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D) : Prop :=
  ∀ p, Wills w0 u p → ¬ Bad p

-- Premisa axiológica (razones objetivas + racionalidad sin carencias,
-- Swinburne): un agente sin influencia externa no quiere lo que sabe malo.
def RationalNoDefect (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) : Prop :=
  ∀ x p, (∀ Z, ¬ M.G w0 Z (fun y => y = x)) → K w0 x (fun _ => Bad p) → ¬ Wills w0 x p

-- SUFICIENCIA (0 axiomas).
theorem good_of_rational (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D)
    (hO : Omniscient M K w0 u) (hU : ∀ Z, ¬ M.G w0 Z (fun y => y = u))
    (hR : RationalNoDefect M w0 K Bad Wills) : PerfectlyGood M w0 Bad Wills u :=
  fun p hW hB => hR u p hU (hO (fun _ => Bad p) hB) hW

def CostRND (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) : Prop :=
  ∃ x p, (∀ Z, ¬ M.G w0 Z (fun y => y = x)) ∧ K w0 x (fun _ => Bad p) ∧ Wills w0 x p

theorem rnd_cost (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (h : ¬ RationalNoDefect M w0 K Bad Wills) : CostRND M w0 K Bad Wills :=
  Classical.byContradiction fun hc => h fun x p hU hK hW => hc ⟨x, p, hU, hK, hW⟩

-- ============================================================
-- 84. TEOREMA MAESTRO DE LOS CINCO PISOS
-- ============================================================
structure Premises310 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) : Prop where
  prim : Primitives M w0 ST st Chancy Agential
  plen : ModalPlenitude M w0
  pk : PracticalKnowledge M w0 K Agential
  rnd : RationalNoDefect M w0 K Bad Wills

structure Premises310C (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) : Prop where
  prim : PrimitivesC M w0 ST st Chancy Agential
  plen : ModalPlenitude M w0
  pk : PracticalKnowledge M w0 K Agential
  rnd : RationalNoDefect M w0 K Bad Wills

def SupremeProfile (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D) : Prop :=
  FirstGround M w0 ST Chancy Agential u ∧ Omnipotent M w0 u ∧ Omniscient M K w0 u ∧
  PerfectlyGood M w0 Bad Wills u

-- Versión constructiva: 0 axiomas.
theorem supreme_profile_theorem_dn (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (P : Premises310C M w0 ST st Chancy Agential K Bad Wills) :
    ∃ u, SupremeProfile M w0 ST Chancy Agential K Bad Wills u ∧
      ∀ v, SupremeProfile M w0 ST Chancy Agential K Bad Wills v → v = u := by
  cases first_ground_theorem_dn M w0 ST st Chancy Agential P.prim with
  | intro u hu =>
    have hFG := hu.1
    have hS : SoleSource M w0 u := hFG.2.2.2.2.2.2.1
    have hOP : Omnipotent M w0 u := omnipotent_of_plenitude M w0 u P.prim.p1 hS hFG.1.1
      (fun v hv => (hFG.2.1 v hv).1)
      (fun x hx => P.prim.p5 x u hx (necExC_of_necEx M w0 u hFG.1)) P.plen
    cases hFG.2.2.2.2.2.2.2.2.2 with
    | intro X hX =>
      have hOS : Omniscient M K w0 u :=
        omniscient_of_pk M w0 K Agential u X hX.2.2.1 ((hX.2.1 u).mpr rfl) hFG.1.1 hS P.pk
      exact ⟨u, ⟨hFG, hOP, hOS, good_of_rational M w0 K Bad Wills u hOS hFG.2.2.2.1 P.rnd⟩,
        fun v hv => hu.2 v hv.1⟩

theorem supreme_profile_theorem (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (P : Premises310 M w0 ST st Chancy Agential K Bad Wills) :
    ∃ u, SupremeProfile M w0 ST Chancy Agential K Bad Wills u ∧
      ∀ v, SupremeProfile M w0 ST Chancy Agential K Bad Wills v → v = u :=
  supreme_profile_theorem_dn M w0 ST st Chancy Agential K Bad Wills
    ⟨primitivesC_of_primitives M w0 ST st Chancy Agential P.prim, P.plen, P.pk, P.rnd⟩

-- ENCIERRO v3.10: negar el perfil obliga a pagar al menos uno de 12 precios.
theorem encierro_v310 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (hNo : ¬ ∃ u, SupremeProfile M w0 ST Chancy Agential K Bad Wills u ∧
      ∀ v, SupremeProfile M w0 ST Chancy Agential K Bad Wills v → v = u) :
    (CostA3 M ∨ CostA2 M w0 ∨ CostST M w0 ST st ∨ CostGDG M w0 ∨ CostNB M w0 ∨
     CostDD M w0 ∨ CostCL M w0 ∨ CostDic M w0 Chancy Agential ∨ CostCh M w0 ST Chancy) ∨
    CostPlen M w0 ∨ CostPK M w0 K Agential ∨ CostRND M w0 K Bad Wills := by
  apply Classical.byContradiction
  intro hC
  apply hNo
  apply supreme_profile_theorem M w0 ST st Chancy Agential K Bad Wills
  refine ⟨?_, Classical.byContradiction fun h => hC (Or.inr (Or.inl (plen_cost M w0 h))),
    Classical.byContradiction fun h => hC (Or.inr (Or.inr (Or.inl (pk_cost M w0 K Agential h)))),
    Classical.byContradiction fun h =>
      hC (Or.inr (Or.inr (Or.inr (rnd_cost M w0 K Bad Wills h))))⟩
  apply Classical.byContradiction
  intro hP
  apply hC
  apply Or.inl
  apply Classical.byContradiction
  intro hC9
  apply hP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Classical.byContradiction fun h => hC9 (Or.inl (a3_cost M h))
  · exact Classical.byContradiction fun h => hC9 (Or.inr (Or.inl (a2_cost M w0 h)))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inl (st_cost M w0 ST st h))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inl (gdg_cost M w0 h)))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (nb_cost M w0 h))))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dd_cost M w0 h)))))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cl_cost M w0 h))))))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (dic_cost M w0 Chancy Agential h)))))))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (ch_cost M w0 ST Chancy h)))))))))

-- ============================================================
-- 85. MODELOS: consistencia conjunta y contramodelos de los pisos 2–4
-- ============================================================
def KTruth (M : Model) : M.W → M.D → (M.W → Prop) → Prop := fun w _ p => p w
def WillsNone (M : Model) : M.W → M.D → (M.W → Prop) → Prop := fun _ _ _ => False
def BadNone (M : Model) : (M.W → Prop) → Prop := fun _ => False

theorem pk_truth (M : Model) (w0 : M.W) (Ag : (M.D → Prop) → Prop) :
    PracticalKnowledge M w0 (KTruth M) Ag := fun _ _ _ _ _ hp _ => hp
theorem rnd_none (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) : RationalNoDefect M w0 K Bad (WillsNone M) :=
  fun _ _ _ _ h => h
theorem factive_truth (M : Model) : FactiveK M (KTruth M) := fun _ _ _ h => h

theorem no_profile_of_no_fg (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (h : ¬ ∃ z, FirstGround M w0 ST Chancy Agential z) :
    ¬ ∃ z, SupremeProfile M w0 ST Chancy Agential K Bad Wills z :=
  fun ⟨z, hz⟩ => h ⟨z, hz.1⟩

theorem m3_not_cont_u (v : W3) : ¬ M3.Cont v .u := fun h =>
  match h.2 with
  | ⟨v', hv'⟩ => by cases v' <;> exact hv'.2 trivial

theorem m3_plenitude : ModalPlenitude M3 .w0 := by
  intro v _
  refine ⟨fun Y hNE hAll => ⟨fun x => x = .u, fun _ => Iff.rfl, hNE, fun y hy =>
      ⟨(hAll y hy).1, fun e => by rw [e] at hy; exact m3_not_cont_u v (hAll .u hy)⟩⟩,
    fun X Y0 hG hNE hAll => ⟨hG.1, hNE, fun y hy =>
      ⟨(hAll y hy).1, fun e => by rw [e] at hy; exact m3_not_cont_u v (hAll .u hy)⟩⟩, ?_⟩
  intro x hx
  cases hx with
  | intro X hX =>
    rw [(hX.1.1 x).mp hX.2]
    exact ⟨trivial, fun v' _ => by cases v' <;> exact trivial⟩

-- CONSISTENCIA de TODAS las premisas juntas (M3), con K fáctico y voluntad no vacía.
def BadC : (W3 → Prop) → Prop := fun p => ¬ p .w0
def WillsC : W3 → D3 → (W3 → Prop) → Prop := fun _ _ p => p .w0

theorem supreme_premises_consistent :
    Premises310 M3 .w0 ST_a .a ChM3 AgM3 (KTruth M3) BadC WillsC ∧ FactiveK M3 (KTruth M3) ∧
    WillsC .w0 .u (fun _ => True) ∧
    ∃ z, SupremeProfile M3 .w0 ST_a ChM3 AgM3 (KTruth M3) BadC WillsC z ∧
      ∀ v, SupremeProfile M3 .w0 ST_a ChM3 AgM3 (KTruth M3) BadC WillsC v → v = z :=
  have P : Premises310 M3 .w0 ST_a .a ChM3 AgM3 (KTruth M3) BadC WillsC :=
    ⟨m3_primitives, m3_plenitude, pk_truth M3 .w0 AgM3, fun _ _ _ hK hW => hK hW⟩
  ⟨P, factive_truth M3, trivial, supreme_profile_theorem M3 .w0 ST_a .a ChM3 AgM3 _ _ _ P⟩

-- GRIM no aplica: omnisciencia estratificada + facticidad son consistentes,
-- aunque no exista "conjunto de todas las verdades" (`grim_no_set_of_all_truths`).
theorem grim_does_not_apply :
    (∃ z, Omniscient M3 (KTruth M3) .w0 z ∧ ∀ p, KTruth M3 .w0 z p ↔ p .w0) ∧
    ∀ code : ((W3 → Prop) → Prop) → (W3 → Prop), ¬ ∀ A B, code A = code B → A = B :=
  ⟨⟨.u, fun _ h => h, fun _ => Iff.rfl⟩, fun code h => grim_no_set_of_all_truths W3 code h⟩

-- Creador ciego: todo salvo conocimiento práctico; no es omnisciente.
theorem blind_creator_countermodel :
    Primitives M3 .w0 ST_a .a ChM3 AgM3 ∧ ModalPlenitude M3 .w0 ∧
    ¬ PracticalKnowledge M3 .w0 (fun _ _ _ => False) AgM3 ∧
    RationalNoDefect M3 .w0 (fun _ _ _ => False) (BadNone M3) (WillsNone M3) ∧
    ¬ ∃ z, SupremeProfile M3 .w0 ST_a ChM3 AgM3 (fun _ _ _ => False) (BadNone M3) (WillsNone M3) z :=
  ⟨m3_primitives, m3_plenitude,
   fun h => h (fun x => x = .u) .u (fun _ => True) rfl rfl trivial
     ⟨.w0, Or.inl rfl, trivial, trivial, fun Y hNE hAll =>
       match m3_core.A2 Y hNE hAll with | ⟨X, hX⟩ => ⟨X, hX, hX.1⟩⟩,
   rnd_none M3 .w0 _ _, fun ⟨_, hz⟩ => hz.2.2.1 (fun _ => True) trivial⟩

-- Dios malvado (Stephen Law) e indiferente: pisos 0–3 completos, sin bondad.
def BadEG : (W3 → Prop) → Prop := fun p => ¬ p .w0
def WillsEvil : W3 → D3 → (W3 → Prop) → Prop := fun _ _ p => BadEG p
def WillsIndiff : W3 → D3 → (W3 → Prop) → Prop := fun _ _ _ => True

theorem m3_uncaused_u : ∀ Z, ¬ M3.G .w0 Z (fun y => y = .u) := fun _ hZ => (hZ.2.2 .u rfl).2 rfl

theorem evil_maker_countermodel :
    Primitives M3 .w0 ST_a .a ChM3 AgM3 ∧ ModalPlenitude M3 .w0 ∧
    PracticalKnowledge M3 .w0 (KTruth M3) AgM3 ∧
    ¬ RationalNoDefect M3 .w0 (KTruth M3) BadEG WillsEvil ∧
    (∃ z, FirstGround M3 .w0 ST_a ChM3 AgM3 z ∧ Omnipotent M3 .w0 z ∧
      Omniscient M3 (KTruth M3) .w0 z) ∧
    ¬ ∃ z, SupremeProfile M3 .w0 ST_a ChM3 AgM3 (KTruth M3) BadEG WillsEvil z := by
  refine ⟨m3_primitives, m3_plenitude, pk_truth M3 .w0 AgM3,
    fun h => h .u (fun _ => False) m3_uncaused_u (fun h => h) (fun h => h), ?_,
    fun ⟨_, hz⟩ => hz.2.2.2 (fun _ => False) (fun h => h) (fun h => h)⟩
  cases supreme_profile_theorem M3 .w0 ST_a .a ChM3 AgM3 (KTruth M3) (BadNone M3) (WillsNone M3)
      ⟨m3_primitives, m3_plenitude, pk_truth M3 .w0 AgM3, rnd_none M3 .w0 _ _⟩ with
  | intro z hz => exact ⟨z, hz.1.1, hz.1.2.1, hz.1.2.2.1⟩

theorem indifferent_countermodel :
    Primitives M3 .w0 ST_a .a ChM3 AgM3 ∧ ModalPlenitude M3 .w0 ∧
    PracticalKnowledge M3 .w0 (KTruth M3) AgM3 ∧
    ¬ RationalNoDefect M3 .w0 (KTruth M3) BadEG WillsIndiff ∧
    ¬ ∃ z, SupremeProfile M3 .w0 ST_a ChM3 AgM3 (KTruth M3) BadEG WillsIndiff z :=
  ⟨m3_primitives, m3_plenitude, pk_truth M3 .w0 AgM3,
   fun h => h .u (fun _ => False) m3_uncaused_u (fun h => h) trivial,
   fun ⟨_, hz⟩ => hz.2.2.2 (fun _ => False) trivial (fun h => h)⟩

-- ============================================================
-- 86. PISO 2 (refuerzo, integra el bloque de referencia "v4.0 §81–§85" de
--     Ivan t3400u, verificado lema a lema contra los nombres reales de v3.9/v3.10)
-- ============================================================
-- (a) Fundamento único en un mundo y omnipotencia modal.
def SoleGroundAt (M : Model) (v : M.W) (u : M.D) : Prop := M.E v u ∧ SoleSource M v u

def ModalOmnipotent (M : Model) (w0 : M.W) (u : M.D) : Prop :=
  ∀ v, M.R w0 v → SoleGroundAt M v u

-- La omnipotencia contrafáctica de §81 EQUIVALE a fuente única en w0 y en todo
-- mundo accesible (0 axiomas): `CanBring` no añade nada oculto.
theorem omnipotent_iff_modal (M : Model) (w0 : M.W) (u : M.D) :
    Omnipotent M w0 u ↔ SoleGroundAt M w0 u ∧ ModalOmnipotent M w0 u := by
  constructor
  · intro h
    refine ⟨?_, fun v hv => ?_⟩
    · cases h (fun w => w = w0) (Or.inl rfl) with
      | intro v' hv' =>
        have e : v' = w0 := hv'.2.1
        rw [e] at hv'
        exact ⟨hv'.2.2.1, hv'.2.2.2⟩
    · cases h (fun w => w = v) (Or.inr ⟨v, hv, rfl⟩) with
      | intro v' hv' =>
        have e : v' = v := hv'.2.1
        rw [e] at hv'
        exact ⟨hv'.2.2.1, hv'.2.2.2⟩
  · intro h p hp
    cases hp with
    | inl hp0 => exact ⟨w0, Or.inl rfl, hp0, h.1.1, h.1.2⟩
    | inr hp1 =>
      cases hp1 with
      | intro v hv => exact ⟨v, Or.inr hv.1, hv.2, (h.2 v hv.1).1, (h.2 v hv.1).2⟩

-- Poder máximo (contrafáctico): toda pluralidad contingente no vacía que ALGO
-- fundamenta en un mundo accesible la fundamenta {u} mismo. Usa extensionalidad
-- (propext/funext): CLÁSICO en la tabla.
def MaximalPower (M : Model) (w0 : M.W) (u : M.D) : Prop :=
  ∀ v, M.R w0 v → ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont v y) →
    (∃ X, M.G v X Y) → M.G v (fun x => x = u) Y

theorem maximalPower_of_modal (M : Model) (w0 : M.W) (u : M.D) (h : ModalOmnipotent M w0 u) :
    MaximalPower M w0 u := by
  intro v hv Y hNE hAll _
  cases (h v hv).2 Y hNE hAll with
  | intro X hX =>
    have e : X = fun x => x = u := funext fun x => propext (hX.2 x)
    rw [← e]
    exact hX.1

-- (b) Paradoja de la piedra BLOQUEADA (0 axiomas): si u es omnipotente, no hay
-- ningún mundo posible con una pluralidad contingente que escape al poder de u.
-- La "piedra que u no puede levantar" sería un estado imposible, y `Omnipotent`
-- sólo cuantifica sobre estados posibles (`PossibleSt`).
theorem stone_paradox_blocked (M : Model) (w0 : M.W) (u : M.D) (h : Omnipotent M w0 u) :
    ∀ v, (v = w0 ∨ M.R w0 v) → ¬ ∃ Y : M.D → Prop, (∃ y, Y y) ∧ (∀ y, Y y → M.Cont v y) ∧
      ∀ X, M.G v X Y → ¬ X u := by
  intro v hv hStone
  have hS : SoleGroundAt M v u := by
    cases hv with
    | inl e => rw [e]; exact ((omnipotent_iff_modal M w0 u).mp h).1
    | inr r => exact ((omnipotent_iff_modal M w0 u).mp h).2 v r
  cases hStone with
  | intro Y hY =>
    cases hS.2 Y hY.1 hY.2.1 with
    | intro X hX => exact hY.2.2 X hX.1 ((hX.2 u).mpr rfl)

-- Segunda lectura: ningún contingente queda "atado" a u en TODOS los mundos
-- accesibles (u no puede hacer algo contingente que sea a la vez necesario).
theorem stone_no_bound_contingent (M : Model) (w0 : M.W) (y : M.D) (hy : M.Cont w0 y) :
    ¬ ∀ v, M.R w0 v → M.E v y :=
  fun h => match hy.2 with | ⟨v, hv, hn⟩ => hn (h v hv)

-- (c) Cardinalidad, tope de poder y el principio Escoto–Rasmussen.
def HasCardAtLeast {D : Type} (Y : D → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → D, (∀ i j, f i = f j → i = j) ∧ ∀ i, Y (f i)

-- u tiene tope N: en ningún mundo accesible u co-fundamenta más de N cosas.
def PowerCap (M : Model) (w0 : M.W) (u : M.D) (N : Nat) : Prop :=
  ∀ v (Y : M.D → Prop), M.R w0 v → (∃ X, M.G v X Y ∧ X u) → ¬ HasCardAtLeast Y (N + 1)

def NoCap (M : Model) (w0 : M.W) (u : M.D) : Prop := ∀ N, ¬ PowerCap M w0 u N

def UnboundedPower (M : Model) (w0 : M.W) (u : M.D) : Prop :=
  ∀ N, ∃ v Y, M.R w0 v ∧ (∃ X, M.G v X Y ∧ X u) ∧ HasCardAtLeast Y (N + 1)

-- P11 (Escoto; Rasmussen): un límite en el poder de un fundamento existente y
-- operante exige una dependencia externa (algo que lo fundamenta).
def LimitRequiresExternalDep (M : Model) (w0 : M.W) : Prop :=
  ∀ u N, M.E w0 u → (∃ X Y, M.G w0 X Y ∧ X u) → PowerCap M w0 u N →
    ∃ Z, M.G w0 Z (fun y => y = u)

-- Sin tope por aseidad (0 axiomas).
theorem noCap_of_aseity (M : Model) (w0 : M.W) (u : M.D) (hL : LimitRequiresExternalDep M w0)
    (hE : M.E w0 u) (hOp : ∃ X Y, M.G w0 X Y ∧ X u) (hAs : ∀ Z, ¬ M.G w0 Z (fun y => y = u)) :
    NoCap M w0 u :=
  fun N hC => match hL u N hE hOp hC with | ⟨Z, hZ⟩ => hAs Z hZ

-- De "sin tope" a "poder no acotado" (CLÁSICO: extrae un testigo de ¬∀).
theorem unbounded_of_noCap (M : Model) (w0 : M.W) (u : M.D) (h : NoCap M w0 u) :
    UnboundedPower M w0 u := fun N =>
  Classical.byContradiction fun hn => h N fun v Y hv hX hC => hn ⟨v, Y, hv, hX, hC⟩

def CostCap (M : Model) (w0 : M.W) : Prop :=
  ∃ u N, M.E w0 u ∧ (∃ X Y, M.G w0 X Y ∧ X u) ∧ PowerCap M w0 u N ∧
    ∀ Z, ¬ M.G w0 Z (fun y => y = u)

theorem cap_cost (M : Model) (w0 : M.W) (h : ¬ LimitRequiresExternalDep M w0) : CostCap M w0 :=
  Classical.byContradiction fun hc => h fun u N hE hOp hC =>
    Classical.byContradiction fun hn => hc ⟨u, N, hE, hOp, hC, fun Z hZ => hn ⟨Z, hZ⟩⟩

-- (d) Primitivos ampliados: P1–P9 + P10 (plenitud modal, §81) + P11.
-- NOTA: el bloque de referencia proponía como P10 `ModalOmniPremises` (CoreAxioms
-- + UniqueNec + DistDown + NoCGN en cada mundo accesible). No se adoptó: esas
-- premisas no dicen que el fundamento de v sea el MISMO u de w0 sin premisas
-- adicionales (no se demostró ni refutó aquí). Se usa `ModalPlenitude`, cuya
-- parte central es NECESARIA (`omnipotent_needs_modal_A2`).
structure Primitives40C (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) : Prop where
  prim : PrimitivesC M w0 ST st Chancy Agential
  p10 : ModalPlenitude M w0
  p11 : LimitRequiresExternalDep M w0

structure Primitives40 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) : Prop where
  prim : Primitives M w0 ST st Chancy Agential
  p10 : ModalPlenitude M w0
  p11 : LimitRequiresExternalDep M w0

def Profile40 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy Agential : (M.D → Prop) → Prop) (u : M.D) : Prop :=
  FirstGround M w0 ST Chancy Agential u ∧ Omnipotent M w0 u ∧ ModalOmnipotent M w0 u ∧
  NoCap M w0 u

-- 0 axiomas.
theorem first_ground40_theorem_dn (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (P : Primitives40C M w0 ST st Chancy Agential) :
    ∃ u, Profile40 M w0 ST Chancy Agential u ∧
      ∀ v, Profile40 M w0 ST Chancy Agential v → v = u := by
  cases power_floor M w0 ST st Chancy Agential P.prim P.p10 with
  | intro u hu =>
    have hOM := ((omnipotent_iff_modal M w0 u).mp hu.2).2
    have hOp : ∃ X Y, M.G w0 X Y ∧ X u :=
      match hu.1.2.2.2.2.2.2.1 (fun y => y = st) ⟨st, rfl⟩
          (fun y hy => by rw [hy]; exact P.prim.p3.2) with
      | ⟨X, hX⟩ => ⟨X, _, hX.1, (hX.2 u).mpr rfl⟩
    refine ⟨u, ⟨hu.1, hu.2, hOM, noCap_of_aseity M w0 u P.p11 hu.1.1.1 hOp hu.1.2.2.2.1⟩,
      fun v hv => ?_⟩
    exact P.prim.p5 v u (necExC_of_necEx M w0 v hv.1.1) (necExC_of_necEx M w0 u hu.1.1)

-- Versión clásica: añade poder máximo y no acotado.
theorem first_ground40_theorem (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (P : Primitives40 M w0 ST st Chancy Agential) :
    ∃ u, (Profile40 M w0 ST Chancy Agential u ∧ MaximalPower M w0 u ∧ UnboundedPower M w0 u) ∧
      ∀ v, Profile40 M w0 ST Chancy Agential v → v = u := by
  cases first_ground40_theorem_dn M w0 ST st Chancy Agential
      ⟨primitivesC_of_primitives M w0 ST st Chancy Agential P.prim, P.p10, P.p11⟩ with
  | intro u hu =>
    exact ⟨u, ⟨hu.1, maximalPower_of_modal M w0 u hu.1.2.2.1,
      unbounded_of_noCap M w0 u hu.1.2.2.2⟩, hu.2⟩

-- Disyuntiva: negar el perfil del piso 2 reforzado cuesta uno de 11 precios.
theorem first_ground40_disjunctive (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop)
    (hNo : ¬ ∃ u, Profile40 M w0 ST Chancy Agential u ∧
      ∀ v, Profile40 M w0 ST Chancy Agential v → v = u) :
    (CostA3 M ∨ CostA2 M w0 ∨ CostST M w0 ST st ∨ CostGDG M w0 ∨ CostNB M w0 ∨
     CostDD M w0 ∨ CostCL M w0 ∨ CostDic M w0 Chancy Agential ∨ CostCh M w0 ST Chancy) ∨
    CostPlen M w0 ∨ CostCap M w0 := by
  apply Classical.byContradiction
  intro hC
  apply hNo
  apply first_ground40_theorem_dn M w0 ST st Chancy Agential
  refine ⟨?_, Classical.byContradiction fun h => hC (Or.inr (Or.inl (plen_cost M w0 h))),
    Classical.byContradiction fun h => hC (Or.inr (Or.inr (cap_cost M w0 h)))⟩
  apply primitivesC_of_primitives
  apply Classical.byContradiction
  intro hP
  apply hC
  apply Or.inl
  apply Classical.byContradiction
  intro hC9
  apply hP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Classical.byContradiction fun h => hC9 (Or.inl (a3_cost M h))
  · exact Classical.byContradiction fun h => hC9 (Or.inr (Or.inl (a2_cost M w0 h)))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inl (st_cost M w0 ST st h))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inl (gdg_cost M w0 h)))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (nb_cost M w0 h))))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dd_cost M w0 h)))))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cl_cost M w0 h))))))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (dic_cost M w0 Chancy Agential h)))))))))
  · exact Classical.byContradiction fun h =>
      hC9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (ch_cost M w0 ST Chancy h)))))))))

-- NO es crítica interna: P5–P8, P10 y P11 NO son compromisos naturalistas
-- (ver `nat_outside_table` y `nat_outside_P10_P11`). Sólo dice: quien acepte
-- TODO esto y niegue el perfil se contradice.
theorem atheist_full40_contradiction (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (N : NaturalistCommitments M w0 ST st Chancy)
    (hA2 : M.AxA2 w0) (hNB : M.NoBruteNecessaryMultiplicity w0) (hDD : DistDownCont M w0)
    (hCl : ClarkeR M w0) (hDic : Dichotomy M w0 Chancy Agential)
    (hPl : ModalPlenitude M w0) (hL : LimitRequiresExternalDep M w0)
    (hDeny : ¬ ∃ z, Profile40 M w0 ST Chancy Agential z) : False :=
  match first_ground40_theorem M w0 ST st Chancy Agential
    ⟨⟨N.nNoSelf, hA2, nc_stprem M w0 ST st Chancy N, N.nDependence, hNB, hDD, hCl, hDic,
      N.nChance⟩, hPl, hL⟩ with
  | ⟨z, hz, _⟩ => hDeny ⟨z, hz.1⟩

-- (e) Modelo de consistencia MInfGround (el "M_InfGod" del bloque de referencia): mundos Nat, dominio Option Nat;
-- `none` existe siempre; `some k` existe en n sii n ≠ k; G: X = {none}.
def EInf : Nat → Option Nat → Prop
  | _, none => True
  | n, some k => k ≠ n

def MInfGround : Model where
  W := Nat
  R := fun _ _ => True
  D := Option Nat
  E := EInf
  G := fun w X Y => (∀ x, X x ↔ x = none) ∧ (∃ y, Y y) ∧ ∀ y, Y y → EInf w y ∧ y ≠ none

def ST_i : Nat → Option Nat → Prop := fun _ x => x = some 1
def ChInf : (Option Nat → Prop) → Prop := fun X => ∃ x, X x ∧ ST_i (0 : Nat) x
def AgInf : (Option Nat → Prop) → Prop := fun X => X none

theorem inf_cont_iff (w : Nat) (y : Option Nat) : MInfGround.Cont w y ↔ (EInf w y ∧ y ≠ none) := by
  constructor
  · intro h
    refine ⟨h.1, fun e => ?_⟩
    rw [e] at h
    cases h.2 with | intro v hv => exact hv.2 trivial
  · intro h
    cases y with
    | none => exact (h.2 rfl).elim
    | some k => exact ⟨h.1, k, trivial, fun hk => hk rfl⟩

theorem inf_only_none (w : Nat) (x : Option Nat) (h : MInfGround.NecEx w x) : x = none := by
  cases x with
  | none => rfl
  | some k => exact ((h.2 k trivial) rfl).elim

theorem inf_nec_none (w : Nat) : MInfGround.NecEx w none := ⟨trivial, fun _ _ => trivial⟩

theorem inf_A3 : MInfGround.AxA3 := by
  intro w X Y hG
  refine ⟨⟨none, (hG.1 none).mpr rfl⟩, fun x hx => ?_, fun y hy => (hG.2.2 y hy).1,
    fun x hx hy => (hG.2.2 x hy).2 ((hG.1 x).mp hx)⟩
  rw [(hG.1 x).mp hx]
  exact trivial

theorem inf_A2 (w : Nat) : MInfGround.AxA2 w := fun _ hNE hAll =>
  ⟨fun x => x = none, fun _ => Iff.rfl, hNE, fun y hy => (inf_cont_iff w y).mp (hAll y hy)⟩

theorem inf_distDown (w : Nat) : DistDownCont MInfGround w := fun _ _ hG hNE hAll =>
  ⟨hG.1, hNE, fun y hy => (inf_cont_iff w y).mp (hAll y hy)⟩

theorem inf_primitives : Primitives MInfGround (0 : Nat) ST_i (some 1) ChInf AgInf := by
  refine ⟨inf_A3, inf_A2 0, ⟨fun x hx => ?_, ?_⟩, ?_, ?_, inf_distDown 0,
    clarkeR_of_trans MInfGround (0 : Nat) (fun _ _ _ _ _ => trivial),
    fun _ hX => Or.inr ((hX.1.1 none).mpr rfl), fun _ h => h⟩
  · rw [show x = some 1 from hx]
    exact ⟨fun h => Nat.one_ne_zero h, fun _ h => h⟩
  · exact (inf_cont_iff 0 (some 1)).mpr ⟨fun h => Nat.one_ne_zero h, fun h => by cases h⟩
  · intro X Y hG v _ _ x hx
    rw [(hG.1 x).mp hx]
    exact trivial
  · intro Y h2 hN
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h =>
        exfalso
        apply h.2.2
        rw [inf_only_none 0 y1 (hN y1 h.1), inf_only_none 0 y2 (hN y2 h.2.1)]

theorem inf_plenitude : ModalPlenitude MInfGround (0 : Nat) := by
  intro v _
  refine ⟨inf_A2 v, inf_distDown v, fun x hx => ?_⟩
  cases hx with
  | intro X hX =>
    rw [(hX.1.1 x).mp hX.2]
    exact inf_nec_none 0

-- `none` co-fundamenta en w0 = 0 una pluralidad de cualquier tamaño finito.
theorem inf_big (N : Nat) :
    MInfGround.G (0 : Nat) (fun x => x = none) (fun y => ∃ i : Fin (N + 1), y = some (i.val + 1)) ∧
    HasCardAtLeast (fun y : Option Nat => ∃ i : Fin (N + 1), y = some (i.val + 1)) (N + 1) := by
  refine ⟨⟨fun _ => Iff.rfl, ⟨some 1, ⟨0, Nat.succ_pos N⟩, rfl⟩, fun y hy => ?_⟩,
    fun i => some (i.val + 1), fun i j h => ?_, fun i => ⟨i, rfl⟩⟩
  · cases hy with
    | intro i hi =>
      rw [hi]
      exact ⟨fun h => Nat.succ_ne_zero i.val h, fun h => by cases h⟩
  · have e : i.val + 1 = j.val + 1 := Option.some.inj h
    exact Fin.ext (Nat.succ.inj e)

theorem inf_noCap_none : NoCap MInfGround (0 : Nat) none := fun N hC =>
  hC (0 : Nat) _ trivial ⟨_, (inf_big N).1, rfl⟩ (inf_big N).2

theorem inf_P11 : LimitRequiresExternalDep MInfGround (0 : Nat) := by
  intro u N _ hOp hC
  cases hOp with
  | intro X h => cases h with
    | intro Y hG =>
      have e : u = none := (hG.1.1 u).mp hG.2
      rw [e] at hC
      exact (inf_noCap_none N hC).elim

-- CONSISTENCIA de P1–P11 + PK + RND, con poder no acotado.
theorem inf_ground_consistent :
    Primitives40 MInfGround (0 : Nat) ST_i (some 1) ChInf AgInf ∧
    PracticalKnowledge MInfGround (0 : Nat) (KTruth MInfGround) AgInf ∧
    RationalNoDefect MInfGround (0 : Nat) (KTruth MInfGround) (BadNone MInfGround) (WillsNone MInfGround) ∧
    UnboundedPower MInfGround (0 : Nat) none :=
  ⟨⟨inf_primitives, inf_plenitude, inf_P11⟩, pk_truth _ _ _, rnd_none _ _ _ _,
   fun N => ⟨(0 : Nat), _, trivial, ⟨_, (inf_big N).1, rfl⟩, (inf_big N).2⟩⟩

-- (f) Mutantes de P10 y P11.
-- P10: MInfGround con el fundamento operando sólo en w0 = 0 (McEar infinito).
def MInfMc : Model where
  W := Nat
  R := fun _ _ => True
  D := Option Nat
  E := EInf
  G := fun w X Y => w = 0 ∧ MInfGround.G w X Y

theorem infmc_not_plenitude : ¬ ModalPlenitude MInfMc (0 : Nat) := by
  intro h
  cases (h (1 : Nat) trivial).1 (fun y => y = some 0) ⟨_, rfl⟩
      (fun y hy => by
        rw [hy]
        exact ⟨fun e => Nat.zero_ne_one e, (0 : Nat), trivial, fun h => h rfl⟩) with
  | intro X hX => exact Nat.one_ne_zero hX.1

theorem infmc_P11 : LimitRequiresExternalDep MInfMc (0 : Nat) := by
  intro u N _ hOp hC
  cases hOp with
  | intro X h => cases h with
    | intro Y hG =>
      have e : u = none := (hG.1.2.1 u).mp hG.2
      rw [e] at hC
      exact (hC (0 : Nat) _ trivial ⟨_, ⟨rfl, (inf_big N).1⟩, rfl⟩ (inf_big N).2).elim

theorem fg_mut_P10 :
    Primitives MInfMc (0 : Nat) ST_i (some 1) ChInf AgInf ∧ ¬ ModalPlenitude MInfMc (0 : Nat) ∧
    LimitRequiresExternalDep MInfMc (0 : Nat) ∧
    ¬ ∃ z, Profile40 MInfMc (0 : Nat) ST_i ChInf AgInf z := by
  have P := inf_primitives
  refine ⟨⟨?_, fun Y hNE hAll => match P.p2 Y hNE hAll with | ⟨X, h⟩ => ⟨X, rfl, h⟩,
    P.p3, fun X Y hG v hv hY => P.p4 X Y hG.2 v hv hY, ?_,
    fun X Y0 hG hNE hAll => ⟨rfl, P.p6 X Y0 hG.2 hNE hAll⟩,
    clarkeR_of_trans MInfMc (0 : Nat) (fun _ _ _ _ _ => trivial),
    fun _ hX => Or.inr ((hX.1.2.1 none).mpr rfl), fun _ h => h⟩,
    infmc_not_plenitude, infmc_P11, fun h => ?_⟩
  · intro w X Y hG
    cases hG with
    | intro hw h => exact inf_A3 w X Y h
  · intro Y h2 hN
    cases P.p5 Y h2 hN with
    | intro X h => exact ⟨X, rfl, h⟩
  · cases h with
    | intro z hz =>
      have hA2 := omnipotent_needs_modal_A2 MInfMc (0 : Nat) z hz.2.1 (1 : Nat) trivial
      cases hA2 (fun y => y = some 0) ⟨_, rfl⟩
          (fun y hy => by
            rw [hy]
            exact ⟨fun e => Nat.zero_ne_one e, (0 : Nat), trivial, fun h => h rfl⟩) with
      | intro X hX => exact Nat.one_ne_zero hX.1

-- P11: M3 tiene TOPE 2 (palomar Fin 3 → {a,b}): Demiurgo finito.
theorem d3_three_nonu (x y z : D3) : x ≠ .u → y ≠ .u → z ≠ .u → x ≠ y → x ≠ z → y ≠ z → False := by
  cases x <;> cases y <;> cases z <;> intro h1 h2 h3 h4 h5 h6 <;>
    first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl | exact h5 rfl | exact h6 rfl

theorem m3_powerCap2 : PowerCap M3 .w0 .u 2 := by
  intro v Y _ hX hC
  cases hX with
  | intro X hX =>
    cases hC with
    | intro f hf =>
      have nu : ∀ i, f i ≠ .u := fun i => (hX.1.2.2 (f i) (hf.2 i)).2
      exact d3_three_nonu (f 0) (f 1) (f 2) (nu 0) (nu 1) (nu 2)
        (fun e => absurd (hf.1 0 1 e) (by decide))
        (fun e => absurd (hf.1 0 2 e) (by decide))
        (fun e => absurd (hf.1 1 2 e) (by decide))

theorem fg_mut_P11 :
    Primitives M3 .w0 ST_a .a ChM3 AgM3 ∧ ModalPlenitude M3 .w0 ∧
    ¬ LimitRequiresExternalDep M3 .w0 ∧ PowerCap M3 .w0 .u 2 ∧
    ¬ ∃ z, Profile40 M3 .w0 ST_a ChM3 AgM3 z := by
  have hOp : ∃ X Y, M3.G .w0 X Y ∧ X .u :=
    ⟨fun x => x = .u, fun y => y = .a, ⟨fun _ => Iff.rfl, ⟨.a, rfl⟩,
      fun y hy => by rw [hy]; exact ⟨trivial, fun h => D3.noConfusion h⟩⟩, rfl⟩
  have hNot : ¬ LimitRequiresExternalDep M3 .w0 := fun h =>
    match h .u 2 trivial hOp m3_powerCap2 with | ⟨Z, hZ⟩ => m3_uncaused_u Z hZ
  refine ⟨m3_primitives, m3_plenitude, hNot, m3_powerCap2, fun h => ?_⟩
  cases h with
  | intro z hz =>
    have e : z = .u := e3_only_u z (fun v => hz.1.1.2 v trivial)
    rw [e] at hz
    exact hz.2.2.2 2 m3_powerCap2

-- (g) P10 y P11 quedan FUERA de los compromisos naturalistas (0 axiomas):
-- compromisos + A2 se satisfacen con ¬P10 (MInfMc) y con ¬P11 (M3).
theorem nat_outside_P10_P11 :
    (NaturalistCommitments MInfMc (0 : Nat) ST_i (some 1) ChInf ∧ MInfMc.AxA2 (0 : Nat) ∧
      ¬ ModalPlenitude MInfMc (0 : Nat)) ∧
    (NaturalistCommitments M3 .w0 ST_a .a ChM3 ∧ M3.AxA2 .w0 ∧
      ¬ LimitRequiresExternalDep M3 .w0) :=
  have P := fg_mut_P10.1
  ⟨⟨nc_of_parts _ _ _ _ _ P.p1 P.p3 P.p4 P.p9, P.p2, fg_mut_P10.2.1⟩,
   ⟨m3_nc, m3_core.A2, fg_mut_P11.2.2.1⟩⟩

-- ============================================================
-- 87. TABLA DE MUTANTES COMPLETA (12 premisas): en cada fila valen las
--     otras 11 y no existe el perfil de cinco pisos
-- ============================================================
theorem cont_empty_self (M : Model) (v : M.W) (h : ∀ v', M.R v v' → v' = v) :
    ∀ y, ¬ M.Cont v y := fun y hc =>
  match hc.2 with
  | ⟨v', hR, hn⟩ => by rw [h v' hR] at hn; exact hn hc.1

theorem ma3_plenitude : ModalPlenitude MA3 .w0 := by
  intro v _
  refine ⟨fun Y hNE _ => ⟨fun x => x = .u, fun _ => Iff.rfl, hNE⟩,
    fun X Y0 hG hNE _ => ⟨hG.1, hNE⟩, ?_⟩
  intro x hx
  cases hx with
  | intro X hX =>
    rw [(hX.1.1 x).mp hX.2]
    exact ⟨trivial, fun v' _ => by cases v' <;> exact trivial⟩

theorem mgd_plenitude : ModalPlenitude MGd .w0 := by
  have T := fg_mut_GDG
  intro v _
  cases v with
  | w0 =>
    refine ⟨T.2.1, T.2.2.2.2.2.1, fun x hx => ?_⟩
    cases hx with
    | intro X hX =>
      cases hX.1.2 with
      | inl h =>
        rw [(h.1 x).mp hX.2]
        exact ⟨trivial, fun v' _ => by cases v' <;> exact trivial⟩
      | inr h => exact absurd ((h.2 .u).mpr rfl) mgd_not_cont_u
  | w1 =>
    refine ⟨fun Y hNE hAll => ?_, fun _ _ hG => W2.noConfusion hG.1,
      fun x hx => match hx with | ⟨_, hG, _⟩ => W2.noConfusion hG.1⟩
    exfalso
    cases hNE with
    | intro y hy =>
      have hc := hAll y hy
      cases y with
      | u => cases hc.2 with | intro v' hv' => cases v' <;> exact hv'.2 trivial
      | c => exact hc.1
      | k => exact hc.1

theorem mnb_plenitude : ModalPlenitude MNb .w0 := by
  have T := fg_mut_NoBrute
  intro v _
  cases v with
  | w0 =>
    refine ⟨T.2.1, T.2.2.2.2.2.1, fun x hx => ?_⟩
    cases hx with
    | intro X hX =>
      cases (hX.1.2.1 x).mp hX.2 with
      | inl e => rw [e]; exact ⟨trivial, fun v' _ => by cases v' <;> exact trivial⟩
      | inr e => rw [e]; exact ⟨trivial, fun v' _ => by cases v' <;> exact trivial⟩
  | w1 =>
    refine ⟨fun Y hNE hAll => ?_, fun _ _ hG => W2.noConfusion hG.1,
      fun x hx => match hx with | ⟨_, hG, _⟩ => W2.noConfusion hG.1⟩
    exfalso
    cases hNE with
    | intro y hy =>
      have hc := hAll y hy
      cases y with
      | u1 => cases hc.2 with | intro v' hv' => cases v' <;> exact hv'.2 trivial
      | u2 => cases hc.2 with | intro v' hv' => cases v' <;> exact hv'.2 trivial
      | c => exact hc.1

-- (A2') marco NO reflexivo en w0: A2 falla en w0 y la plenitud vale.
def RA2 : W2 → W2 → Prop
  | .w0, .w1 => True
  | .w1, .w1 => True
  | _, _ => False

def EA2 : W2 → DQ → Prop
  | .w0, _ => True
  | .w1, .u => True
  | .w1, .c => False

def MA2n : Model where
  W := W2
  R := RA2
  D := DQ
  E := EA2
  G := fun _ _ _ => False

def ST_q2 : W2 → DQ → Prop := fun _ x => x = .c

theorem ma2n_cont_c : MA2n.Cont .w0 .c := ⟨trivial, .w1, trivial, fun h => h⟩

theorem ma2n_only_u (x : DQ) (h : MA2n.NecEx .w0 x) : x = .u := by
  cases x with
  | u => rfl
  | c => exact False.elim (h.2 .w1 trivial)

theorem fg_mut_A2n :
    MA2n.AxA3 ∧ ¬ MA2n.AxA2 .w0 ∧ STPrem MA2n .w0 ST_q2 .c ∧ GDG MA2n .w0 ∧
    MA2n.NoBruteNecessaryMultiplicity .w0 ∧ DistDownCont MA2n .w0 ∧ ClarkeR MA2n .w0 ∧
    Dichotomy MA2n .w0 (fun X => ∃ x, X x ∧ ST_q2 .w0 x) (fun X => X .u) ∧
    ChanceNeedsST MA2n .w0 ST_q2 (fun X => ∃ x, X x ∧ ST_q2 .w0 x) ∧
    ModalPlenitude MA2n .w0 ∧
    ¬ ∃ z, FirstGround MA2n .w0 ST_q2 (fun X => ∃ x, X x ∧ ST_q2 .w0 x) (fun X => X .u) z := by
  refine ⟨fun _ _ _ h => h.elim,
    fun h => match h (fun y => y = .c) ⟨.c, rfl⟩ (fun y hy => by rw [hy]; exact ma2n_cont_c) with
      | ⟨_, hX⟩ => hX,
    ⟨fun x hx => by rw [show x = .c from hx]; exact ⟨trivial, fun _ h => h⟩, ma2n_cont_c⟩,
    fun _ _ h => h.elim, ?_, fun _ _ h => h.elim, ?_, fun _ hX => hX.1.elim, fun _ h => h, ?_, ?_⟩
  · intro Y h2 hN
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h =>
        exfalso
        apply h.2.2
        rw [ma2n_only_u y1 (hN y1 h.1), ma2n_only_u y2 (hN y2 h.2.1)]
  · intro z hz _ _ v _ _ _
    rw [ma2n_only_u z hz]
    cases v <;> exact trivial
  · intro v hv
    cases v with
    | w0 => exact False.elim hv
    | w1 =>
      have hE : ∀ y, ¬ MA2n.Cont .w1 y := cont_empty_self MA2n .w1 (fun v' hR => by
        cases v' with
        | w0 => exact False.elim hR
        | w1 => rfl)
      exact ⟨fun _ hNE hAll => match hNE with | ⟨y, hy⟩ => (hE y (hAll y hy)).elim,
        fun _ _ h => h.elim, fun _ hx => match hx with | ⟨_, h, _⟩ => h.elim⟩
  · intro h
    cases h with
    | intro z hz =>
      cases hz.2.2.2.2.2.2.1 (fun y => y = .c) ⟨.c, rfl⟩
          (fun y hy => by rw [hy]; exact ma2n_cont_c) with
      | intro _ hX => exact hX.1

-- (DD') versión no reflexiva de MDd.
def RDn : W3 → W3 → Prop
  | .w0, .w1 => True
  | .w0, .w2 => True
  | .w1, .w1 => True
  | .w2, .w2 => True
  | _, _ => False

def MDdn : Model where
  W := W3
  R := RDn
  D := D3
  E := EDD
  G := MDd.G

theorem mddn_cont_iff (y : D3) : MDdn.Cont .w0 y ↔ (y = .a ∨ y = .b) := by
  constructor
  · intro h
    cases y with
    | u =>
      cases h.2 with
      | intro v hv =>
        cases v with
        | w0 => exact False.elim hv.1
        | w1 => exact (hv.2 trivial).elim
        | w2 => exact (hv.2 trivial).elim
    | a => exact Or.inl rfl
    | b => exact Or.inr rfl
  · intro h
    cases h with
    | inl e => rw [e]; exact ⟨trivial, .w1, trivial, fun h => h⟩
    | inr e => rw [e]; exact ⟨trivial, .w2, trivial, fun h => h⟩

theorem mddn_only_u (x : D3) (h : MDdn.NecEx .w0 x) : x = .u := by
  cases x with
  | u => rfl
  | a => exact False.elim (h.2 .w1 trivial)
  | b => exact False.elim (h.2 .w2 trivial)

theorem fg_mut_DistDown_n :
    MDdn.AxA3 ∧ MDdn.AxA2 .w0 ∧ STPrem MDdn .w0 ST_a .a ∧ GDG MDdn .w0 ∧
    MDdn.NoBruteNecessaryMultiplicity .w0 ∧ ¬ DistDownCont MDdn .w0 ∧ ClarkeR MDdn .w0 ∧
    Dichotomy MDdn .w0 ChM3 AgM3 ∧ ChanceNeedsST MDdn .w0 ST_a ChM3 ∧
    ModalPlenitude MDdn .w0 ∧ ¬ ∃ z, FirstGround MDdn .w0 ST_a ChM3 AgM3 z := by
  have hCa : MDdn.Cont .w0 .a := (mddn_cont_iff .a).mpr (Or.inl rfl)
  have hGC : MDdn.G .w0 (fun x => x = .u) (MDdn.Cont .w0) :=
    ⟨rfl, Or.inl ⟨fun _ => Iff.rfl, Or.inl mddn_cont_iff⟩⟩
  have hNotA : ∀ X, ¬ MDdn.G .w0 X (fun y => y = .a) ∨ ¬ ∀ x, X x ↔ x = .u := by
    intro X
    apply Classical.byContradiction
    intro hn
    have hG : MDdn.G .w0 X (fun y => y = .a) :=
      Classical.byContradiction fun h => hn (Or.inl h)
    have hX : ∀ x, X x ↔ x = .u := Classical.byContradiction fun h => hn (Or.inr h)
    cases hG.2 with
    | inl h1 =>
      cases h1.2 with
      | inl h2 =>
        have e : D3.b = D3.a := (h2 .b).mpr (Or.inr rfl)
        cases e
      | inr h2 =>
        have e : D3.a = D3.b := (h2 .a).mp rfl
        cases e
    | inr h1 =>
      have e : D3.u = D3.b := (h1.1 .u).mp ((hX .u).mpr rfl)
      cases e
  have hAg : ∀ X, MDdn.G .w0 X (MDdn.Cont .w0) → X .u := by
    intro X hX
    cases hX.2 with
    | inl h => exact (h.1 .u).mpr rfl
    | inr h =>
      have e : D3.b = D3.a := (h.2 .b).mp ((mddn_cont_iff .b).mpr (Or.inr rfl))
      cases e
  have hEmpty : ∀ v, v ≠ W3.w0 → ∀ (Y : D3 → Prop), (∃ y, Y y) → (∀ y, Y y → MDdn.Cont v y) →
      False := by
    intro v hv Y hNE hAll
    cases hNE with
    | intro y hy =>
      cases v with
      | w0 => exact hv rfl
      | w1 =>
        exact cont_empty_self MDdn .w1 (fun v' hR => by
          cases v' with
          | w0 => exact False.elim hR
          | w1 => rfl
          | w2 => exact False.elim hR) y (hAll y hy)
      | w2 =>
        exact cont_empty_self MDdn .w2 (fun v' hR => by
          cases v' with
          | w0 => exact False.elim hR
          | w1 => exact False.elim hR
          | w2 => rfl) y (hAll y hy)
  refine ⟨fg_mut_DistDown.1, ?_, ⟨fun x hx => by rw [show x = .a from hx]; exact ⟨trivial, fun _ h => h⟩, hCa⟩,
    ?_, ?_, ?_, ?_, fun X hX => Or.inr (hAg X hX.1), fun _ h => h, ?_, ?_⟩
  · intro Y hNE hAll
    exact fg_mut_DistDown.2.1 Y hNE (fun y hy => (mdd_cont_iff y).mpr ((mddn_cont_iff y).mp (hAll y hy)))
  · intro X Y hG v hv hY x hx
    cases hG.2 with
    | inl h =>
      rw [(h.1 x).mp hx]
      cases v <;> exact trivial
    | inr h =>
      rw [(h.1 x).mp hx]
      have ha := hY .a ((h.2 .a).mpr rfl)
      cases v with
      | w0 => exact False.elim hv
      | w1 => exact False.elim ha
      | w2 => exact False.elim ha
  · intro Y h2 hN
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h =>
        exfalso
        apply h.2.2
        rw [mddn_only_u y1 (hN y1 h.1), mddn_only_u y2 (hN y2 h.2.1)]
  · intro h
    cases hNotA (fun x => x = .u) with
    | inl h1 => exact h1 (h _ (fun y => y = .a) hGC ⟨.a, rfl⟩ (fun y hy => by rw [hy]; exact hCa))
    | inr h1 => exact h1 (fun _ => Iff.rfl)
  · intro z hz _ _ v _ _ _
    rw [mddn_only_u z hz]
    cases v <;> exact trivial
  · intro v hv
    have hne : v ≠ W3.w0 := fun e => by rw [e] at hv; exact hv
    refine ⟨fun Y hNE hAll => (hEmpty v hne Y hNE hAll).elim, fun _ _ hG _ _ => ?_,
      fun x hx => ?_⟩
    · exact (hne hG.1).elim
    · cases hx with
      | intro X hX => exact (hne hX.1.1).elim
  · intro h
    cases h with
    | intro z hz =>
      have e : z = .u := mddn_only_u z hz.1
      subst e
      cases hz.2.2.2.2.2.2.1 (fun y => y = .a) ⟨.a, rfl⟩ (fun y hy => by rw [hy]; exact hCa) with
      | intro X hX =>
        cases hNotA X with
        | inl h1 => exact h1 hX.1
        | inr h1 => exact h1 hX.2

-- (CL') cadena q0 → q1 → q2 → q3: la plenitud (sólo q1) vale, ClarkeR falla en q2→q3.
inductive WQ4 where | q0 | q1 | q2 | q3

def RQ4 : WQ4 → WQ4 → Prop
  | .q0, .q1 => True
  | .q1, .q2 => True
  | .q2, .q3 => True
  | _, _ => False

def EQ4 : WQ4 → DQ → Prop
  | .q0, _ => True
  | .q1, .u => True
  | .q2, .u => True
  | _, _ => False

def MQ4 : Model where
  W := WQ4
  R := RQ4
  D := DQ
  E := EQ4
  G := fun w X Y => w = .q0 ∧ (∀ x, X x ↔ x = .u) ∧ (∃ y, Y y) ∧ ∀ y, Y y → y = .c

def ST_q4 : WQ4 → DQ → Prop := fun _ x => x = .c

theorem mq4_nec_u : MQ4.NecEx .q0 .u := by
  refine ⟨trivial, fun v hv => ?_⟩
  cases v with
  | q0 => exact False.elim hv
  | q1 => exact trivial
  | q2 => exact False.elim hv
  | q3 => exact False.elim hv

theorem mq4_cont_only_c (y : DQ) (h : MQ4.Cont .q0 y) : y = .c := by
  cases y with
  | u => cases h.2 with | intro v hv => exact False.elim (hv.2 (mq4_nec_u.2 v hv.1))
  | c => rfl

theorem mq4_only_u (x : DQ) (h : MQ4.NecEx .q0 x) : x = .u := by
  cases x with
  | u => rfl
  | c => exact False.elim (h.2 .q1 trivial)

theorem fg_mut_Clarke4 :
    MQ4.AxA3 ∧ MQ4.AxA2 .q0 ∧ STPrem MQ4 .q0 ST_q4 .c ∧ GDG MQ4 .q0 ∧
    MQ4.NoBruteNecessaryMultiplicity .q0 ∧ DistDownCont MQ4 .q0 ∧ ¬ ClarkeR MQ4 .q0 ∧
    Dichotomy MQ4 .q0 (fun X => ∃ x, X x ∧ ST_q4 .q0 x) (fun X => X .u) ∧
    ChanceNeedsST MQ4 .q0 ST_q4 (fun X => ∃ x, X x ∧ ST_q4 .q0 x) ∧
    ModalPlenitude MQ4 .q0 ∧
    ¬ ∃ z, FirstGround MQ4 .q0 ST_q4 (fun X => ∃ x, X x ∧ ST_q4 .q0 x) (fun X => X .u) z := by
  refine ⟨?_, fun Y hNE hAll => ⟨fun x => x = .u, rfl, fun _ => Iff.rfl, hNE,
      fun y hy => mq4_cont_only_c y (hAll y hy)⟩,
    ⟨fun x hx => by rw [show x = .c from hx]; exact ⟨trivial, fun _ h => h⟩,
      trivial, .q1, trivial, fun h => h⟩, ?_, ?_,
    fun X Y0 hG hNE hAll => ⟨rfl, hG.2.1, hNE, fun y hy => mq4_cont_only_c y (hAll y hy)⟩,
    fun h => h .u mq4_nec_u 2 .q2 .q3 ⟨.q1, trivial, .q2, trivial, rfl⟩ trivial trivial,
    fun _ hX => Or.inr ((hX.1.2.1 .u).mpr rfl), fun _ h => h, ?_, ?_⟩
  · intro w X Y hG
    cases hG with
    | intro hw hb =>
      subst hw
      refine ⟨⟨.u, (hb.1 .u).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
      intro x hx hy
      have e1 := (hb.1 x).mp hx
      have e2 := hb.2.2 x hy
      rw [e1] at e2
      cases e2
  · intro X Y hG v hv _ x hx
    rw [(hG.2.1 x).mp hx]
    exact mq4_nec_u.2 v hv
  · intro Y h2 hN
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h =>
        exfalso
        apply h.2.2
        rw [mq4_only_u y1 (hN y1 h.1), mq4_only_u y2 (hN y2 h.2.1)]
  · intro v hv
    cases v with
    | q0 => exact False.elim hv
    | q2 => exact False.elim hv
    | q3 => exact False.elim hv
    | q1 =>
      have hE : ∀ y, ¬ MQ4.Cont .q1 y := by
        intro y hc
        cases hc.2 with
        | intro v' hv' =>
          cases v' with
          | q0 => exact hv'.1
          | q1 => exact hv'.1
          | q3 => exact hv'.1
          | q2 =>
            cases y with
            | u => exact hv'.2 trivial
            | c => exact hc.1
      exact ⟨fun _ hNE hAll => match hNE with | ⟨y, hy⟩ => (hE y (hAll y hy)).elim,
        fun _ _ hG => WQ4.noConfusion hG.1,
        fun _ hx => match hx with | ⟨_, hG, _⟩ => WQ4.noConfusion hG.1⟩
  · intro h
    cases h with
    | intro z hz =>
      have e := mq4_only_u z hz.1
      subst e
      exact hz.2.2.1 3 .q3 ⟨.q1, trivial, .q2, trivial, .q3, trivial, rfl⟩

-- Nota: `type_of% e` es el enunciado EXACTO del teorema e (fila de §71 o §87),
-- de modo que cada fila repite literalmente las 9 condiciones de su mutante.
-- Extensión común de cada fila: plenitud, PK y RND (con K = verdad, voluntad vacía)
-- y ausencia del perfil de cinco pisos.
def Ext310 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (Ch Ag : (M.D → Prop) → Prop) : Prop :=
  ModalPlenitude M w0 ∧ PracticalKnowledge M w0 (KTruth M) Ag ∧
  RationalNoDefect M w0 (KTruth M) (BadNone M) (WillsNone M) ∧
  ¬ ∃ z, SupremeProfile M w0 ST Ch Ag (KTruth M) (BadNone M) (WillsNone M) z

theorem ext310_of (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (Ch Ag : (M.D → Prop) → Prop)
    (hp : ModalPlenitude M w0) (h : ¬ ∃ z, FirstGround M w0 ST Ch Ag z) : Ext310 M w0 ST Ch Ag :=
  ⟨hp, pk_truth M w0 Ag, rnd_none M w0 _ _, no_profile_of_no_fg M w0 ST Ch Ag _ _ _ h⟩

theorem sp_mut_A3 : type_of% fg_mut_A3 ∧ Ext310 MA3 .w0 ST_a ChM3 AgM3 :=
  ⟨fg_mut_A3, ext310_of MA3 .w0 ST_a ChM3 AgM3 ma3_plenitude fg_mut_A3.2.2.2.2.2.2.2.2.2⟩

theorem sp_mut_ST : type_of% fg_mut_ST ∧ Ext310 M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) AgM3 :=
  ⟨fg_mut_ST, ext310_of M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) AgM3 m3_plenitude fg_mut_ST.2.2.2.2.2.2.2.2.2⟩

theorem sp_mut_GDG : type_of% fg_mut_GDG ∧ Ext310 MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x) (fun X => X .u) :=
  ⟨fg_mut_GDG, ext310_of MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x) (fun X => X .u) mgd_plenitude fg_mut_GDG.2.2.2.2.2.2.2.2.2⟩

theorem sp_mut_NoBrute : type_of% fg_mut_NoBrute ∧ Ext310 MNb .w0 ST_c2 (fun X => ∃ x, X x ∧ ST_c2 .w0 x) (fun X => X .u1) :=
  ⟨fg_mut_NoBrute, ext310_of MNb .w0 ST_c2 (fun X => ∃ x, X x ∧ ST_c2 .w0 x) (fun X => X .u1) mnb_plenitude fg_mut_NoBrute.2.2.2.2.2.2.2.2.2⟩

theorem sp_mut_Dichotomy : type_of% fg_mut_Dichotomy ∧ Ext310 M3 .w0 ST_a (fun _ => False) (fun _ => False) :=
  ⟨fg_mut_Dichotomy, ext310_of M3 .w0 ST_a (fun _ => False) (fun _ => False) m3_plenitude fg_mut_Dichotomy.2.2.2.2.2.2.2.2.2⟩

theorem sp_mut_ChanceST : type_of% fg_mut_ChanceST ∧ Ext310 M3 .w0 ST_a (fun _ => True) (fun _ => False) :=
  ⟨fg_mut_ChanceST, ext310_of M3 .w0 ST_a (fun _ => True) (fun _ => False) m3_plenitude fg_mut_ChanceST.2.2.2.2.2.2.2.2.2⟩

theorem sp_mut_A2 : type_of% fg_mut_A2n ∧ Ext310 MA2n .w0 ST_q2 (fun X => ∃ x, X x ∧ ST_q2 .w0 x) (fun X => X .u) :=
  ⟨fg_mut_A2n, ext310_of MA2n .w0 ST_q2 (fun X => ∃ x, X x ∧ ST_q2 .w0 x) (fun X => X .u) fg_mut_A2n.2.2.2.2.2.2.2.2.2.1 fg_mut_A2n.2.2.2.2.2.2.2.2.2.2⟩

theorem sp_mut_DistDown : type_of% fg_mut_DistDown_n ∧ Ext310 MDdn .w0 ST_a ChM3 AgM3 :=
  ⟨fg_mut_DistDown_n, ext310_of MDdn .w0 ST_a ChM3 AgM3 fg_mut_DistDown_n.2.2.2.2.2.2.2.2.2.1 fg_mut_DistDown_n.2.2.2.2.2.2.2.2.2.2⟩

theorem sp_mut_Clarke : type_of% fg_mut_Clarke4 ∧ Ext310 MQ4 .q0 ST_q4 (fun X => ∃ x, X x ∧ ST_q4 .q0 x) (fun X => X .u) :=
  ⟨fg_mut_Clarke4, ext310_of MQ4 .q0 ST_q4 (fun X => ∃ x, X x ∧ ST_q4 .q0 x) (fun X => X .u) fg_mut_Clarke4.2.2.2.2.2.2.2.2.2.1 fg_mut_Clarke4.2.2.2.2.2.2.2.2.2.2⟩

-- Fila de plenitud (McEar): primitivas, PK y RND valen; plenitud falla; no hay perfil.
theorem sp_mut_Plenitude :
    Primitives MMcEar .w0 ST_a .a ChM3 AgM3 ∧ ¬ ModalPlenitude MMcEar .w0 ∧
    PracticalKnowledge MMcEar .w0 (KTruth MMcEar) AgM3 ∧
    RationalNoDefect MMcEar .w0 (KTruth MMcEar) (BadNone MMcEar) (WillsNone MMcEar) ∧
    ¬ ∃ z, SupremeProfile MMcEar .w0 ST_a ChM3 AgM3 (KTruth MMcEar) (BadNone MMcEar)
      (WillsNone MMcEar) z :=
  ⟨mcear_primitives, mcear_not_plenitude, pk_truth _ _ _, rnd_none _ _ _ _,
   fun ⟨z, hz⟩ => mcear_countermodel.2.2 ⟨z, hz.1, hz.2.1⟩⟩

-- TABLA: 12 filas, una por premisa (P1–P9, plenitud, PK, RND).
theorem supreme_mutant_table :
    type_of% sp_mut_A3 ∧
    type_of% sp_mut_A2 ∧
    type_of% sp_mut_ST ∧
    type_of% sp_mut_GDG ∧
    type_of% sp_mut_NoBrute ∧
    type_of% sp_mut_DistDown ∧
    type_of% sp_mut_Clarke ∧
    type_of% sp_mut_Dichotomy ∧
    type_of% sp_mut_ChanceST ∧
    type_of% sp_mut_Plenitude ∧
    type_of% blind_creator_countermodel ∧
    type_of% evil_maker_countermodel :=
  ⟨sp_mut_A3, sp_mut_A2, sp_mut_ST, sp_mut_GDG, sp_mut_NoBrute, sp_mut_DistDown, sp_mut_Clarke, sp_mut_Dichotomy, sp_mut_ChanceST, sp_mut_Plenitude, blind_creator_countermodel, evil_maker_countermodel⟩

-- ============================================================
-- 88. TABLA `#print axioms` v3.10 (Lean 4.36.0, teoremas de §81–§87)
-- ============================================================
--   soleSource_at                            CONSTRUCTIVO (0 axiomas)
--   omnipotent_of_plenitude                  CONSTRUCTIVO (0 axiomas)
--   omnipotent_needs_modal_A2                CONSTRUCTIVO (0 axiomas)
--   plen_cost                                CLÁSICO (propext, Classical.choice, Quot.sound)
--   power_floor                              CONSTRUCTIVO (0 axiomas)
--   mcear_primitives                         CONSTRUCTIVO (0 axiomas)
--   mcear_not_plenitude                      CONSTRUCTIVO (0 axiomas)
--   mcear_countermodel                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   demi_cont                                CONSTRUCTIVO (0 axiomas)
--   demi_only_none                           CONSTRUCTIVO (0 axiomas)
--   demi_primitives                          CONSTRUCTIVO (0 axiomas)
--   demi_power_up_to_cap                     CONSTRUCTIVO (0 axiomas)
--   demi_capped                              SIN ELECCIÓN (propext)
--   demiurge_countermodel                    SIN ELECCIÓN (propext)
--   omniscient_of_pk                         CONSTRUCTIVO (0 axiomas)
--   omniscient_exact                         CONSTRUCTIVO (0 axiomas)
--   grim_no_set_of_all_truths                CONSTRUCTIVO (0 axiomas)
--   pk_cost                                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   good_of_rational                         CONSTRUCTIVO (0 axiomas)
--   rnd_cost                                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   supreme_profile_theorem_dn               CONSTRUCTIVO (0 axiomas)
--   supreme_profile_theorem                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   encierro_v310                            CLÁSICO (propext, Classical.choice, Quot.sound)
--   pk_truth                                 CONSTRUCTIVO (0 axiomas)
--   rnd_none                                 CONSTRUCTIVO (0 axiomas)
--   factive_truth                            CONSTRUCTIVO (0 axiomas)
--   no_profile_of_no_fg                      CONSTRUCTIVO (0 axiomas)
--   m3_not_cont_u                            CONSTRUCTIVO (0 axiomas)
--   m3_plenitude                             CONSTRUCTIVO (0 axiomas)
--   supreme_premises_consistent              CLÁSICO (propext, Classical.choice, Quot.sound)
--   grim_does_not_apply                      CONSTRUCTIVO (0 axiomas)
--   blind_creator_countermodel               CONSTRUCTIVO (0 axiomas)
--   m3_uncaused_u                            CONSTRUCTIVO (0 axiomas)
--   evil_maker_countermodel                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   indifferent_countermodel                 CONSTRUCTIVO (0 axiomas)
--   omnipotent_iff_modal                     CONSTRUCTIVO (0 axiomas)
--   maximalPower_of_modal                    SIN ELECCIÓN (propext, Quot.sound)
--   stone_paradox_blocked                    CONSTRUCTIVO (0 axiomas)
--   stone_no_bound_contingent                CONSTRUCTIVO (0 axiomas)
--   noCap_of_aseity                          CONSTRUCTIVO (0 axiomas)
--   unbounded_of_noCap                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   cap_cost                                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   first_ground40_theorem_dn                CONSTRUCTIVO (0 axiomas)
--   first_ground40_theorem                   CLÁSICO (propext, Classical.choice, Quot.sound)
--   first_ground40_disjunctive               CLÁSICO (propext, Classical.choice, Quot.sound)
--   atheist_full40_contradiction             CLÁSICO (propext, Classical.choice, Quot.sound)
--   inf_cont_iff                             CONSTRUCTIVO (0 axiomas)
--   inf_only_none                            CONSTRUCTIVO (0 axiomas)
--   inf_nec_none                             CONSTRUCTIVO (0 axiomas)
--   inf_A3                                   CONSTRUCTIVO (0 axiomas)
--   inf_A2                                   CONSTRUCTIVO (0 axiomas)
--   inf_distDown                             CONSTRUCTIVO (0 axiomas)
--   inf_primitives                           SIN ELECCIÓN (propext)
--   inf_plenitude                            CONSTRUCTIVO (0 axiomas)
--   inf_big                                  SIN ELECCIÓN (propext)
--   inf_noCap_none                           SIN ELECCIÓN (propext)
--   inf_P11                                  SIN ELECCIÓN (propext)
--   inf_ground_consistent                    SIN ELECCIÓN (propext)
--   infmc_not_plenitude                      SIN ELECCIÓN (propext)
--   infmc_P11                                SIN ELECCIÓN (propext)
--   fg_mut_P10                               SIN ELECCIÓN (propext)
--   d3_three_nonu                            CONSTRUCTIVO (0 axiomas)
--   m3_powerCap2                             SIN ELECCIÓN (propext)
--   fg_mut_P11                               SIN ELECCIÓN (propext)
--   nat_outside_P10_P11                      SIN ELECCIÓN (propext)
--   cont_empty_self                          CONSTRUCTIVO (0 axiomas)
--   ma3_plenitude                            CONSTRUCTIVO (0 axiomas)
--   mgd_plenitude                            CONSTRUCTIVO (0 axiomas)
--   mnb_plenitude                            CONSTRUCTIVO (0 axiomas)
--   ma2n_cont_c                              SIN ELECCIÓN (propext)
--   ma2n_only_u                              SIN ELECCIÓN (propext)
--   fg_mut_A2n                               SIN ELECCIÓN (propext)
--   mddn_cont_iff                            SIN ELECCIÓN (propext)
--   mddn_only_u                              SIN ELECCIÓN (propext)
--   fg_mut_DistDown_n                        CLÁSICO (propext, Classical.choice, Quot.sound)
--   mq4_nec_u                                SIN ELECCIÓN (propext)
--   mq4_cont_only_c                          SIN ELECCIÓN (propext)
--   mq4_only_u                               SIN ELECCIÓN (propext)
--   fg_mut_Clarke4                           SIN ELECCIÓN (propext)
--   ext310_of                                CONSTRUCTIVO (0 axiomas)
--   sp_mut_A3                                CONSTRUCTIVO (0 axiomas)
--   sp_mut_ST                                CONSTRUCTIVO (0 axiomas)
--   sp_mut_GDG                               CONSTRUCTIVO (0 axiomas)
--   sp_mut_NoBrute                           CONSTRUCTIVO (0 axiomas)
--   sp_mut_Dichotomy                         CLÁSICO (propext, Classical.choice, Quot.sound)
--   sp_mut_ChanceST                          CONSTRUCTIVO (0 axiomas)
--   sp_mut_A2                                SIN ELECCIÓN (propext)
--   sp_mut_DistDown                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   sp_mut_Clarke                            SIN ELECCIÓN (propext)
--   sp_mut_Plenitude                         CLÁSICO (propext, Classical.choice, Quot.sound)
--   supreme_mutant_table                     CLÁSICO (propext, Classical.choice, Quot.sound)
-- Ningún axioma propio; ningún sorry.

-- ############################################################
-- v3.11 — CRÍTICAS t3406u/t3408u: naturalismo científico real,
-- compresión en igualdad de condiciones, condición única de frontera,
-- piso 3 sin petición de principio, asimetría privativa contra Law.
-- ############################################################

-- ============================================================
-- 89. NATURALISMO CIENTÍFICO REAL: explicación local física
-- ============================================================
-- Explicación científica local: todo contingente FÍSICO tiene un fundamento
-- que incluye algo físico (G no es vacío).
def LocalPSR (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop :=
  ∀ y, ST w0 y → M.Cont w0 y → ∃ X, M.G w0 X (fun z => z = y) ∧ ∃ x, X x ∧ ST w0 x

structure NaturalistCommitmentsSci (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) : Prop where
  nc : NaturalistCommitments M w0 ST st Chancy
  locPSR : LocalPSR M w0 ST
  finAgg : PSR_fin M w0

-- M_Carroll_Local: el modelo de M_FinHume leído como naturalismo científico:
-- todo es físico, todo contingente tiene explicación física local, toda
-- pluralidad FINITA está explicada, hay cierre causal físico; NO hay A2 ni
-- ser necesario. (Corrige v3.10: el naturalista NO necesita G ≡ False.)
def M_Carroll_Local : Model := M_FinHume
def ST_all : W2 → Nat → Prop := fun _ _ => True
def ChAll : (Nat → Prop) → Prop := fun X => ∃ x, X x ∧ ST_all .w0 x

theorem carroll_gdg : GDG M_Carroll_Local .w0 := by
  intro X Y hG v _ hY x hx
  cases hG.2 with
  | intro l hl =>
    cases v with
    | w0 => exact trivial
    | w1 =>
      cases hl.1 with
      | intro y hy => exact (hY y ((hl.2.1 y).mpr hy)).elim

theorem carroll_nc : NaturalistCommitments M_Carroll_Local .w0 ST_all (0 : Nat) ChAll :=
  nc_of_parts M_Carroll_Local .w0 ST_all (0 : Nat) ChAll fin_psr_not_enough.2.2.1
    ⟨fun x _ => ⟨trivial, fun v h => by cases v; exact trivial; exact h⟩,
     trivial, .w1, trivial, fun h => h⟩
    carroll_gdg (fun _ h => h)

theorem carroll_local_consistent :
    NaturalistCommitmentsSci M_Carroll_Local .w0 ST_all (0 : Nat) ChAll ∧
    PhysicalClosure M_Carroll_Local .w0 ST_all ∧
    (∃ X Y, M_Carroll_Local.G .w0 X Y) ∧
    ¬ M_Carroll_Local.AxA2 .w0 ∧ (¬ ∃ z, M_Carroll_Local.NecEx .w0 z) ∧
    ¬ NaturalGround M_Carroll_Local .w0 ST_all ChAll := by
  refine ⟨⟨carroll_nc, fun y _ hc => ?_, fin_psr_not_enough.1⟩,
    fun X Y hG _ => match (fin_psr_not_enough.2.2.1 .w0 X Y hG).1 with
      | ⟨x, hx⟩ => ⟨x, hx, trivial⟩, ?_, fin_psr_not_enough.2.2.2.2,
    fin_psr_not_enough.2.2.2.1, fun h => ?_⟩
  · cases finhume_keeps_finite_agg.1 y hc with
    | intro X hX =>
      cases (fin_psr_not_enough.2.2.1 .w0 X _ hX).1 with
      | intro x hx => exact ⟨X, hX, x, hx, trivial⟩
  · cases finhume_keeps_finite_agg.1 (0 : Nat) ⟨trivial, .w1, trivial, fun h => h⟩ with
    | intro X hX => exact ⟨X, _, hX⟩
  · cases h with
    | intro X hX =>
      cases hX.2.1 with
      | intro z hz => exact fin_psr_not_enough.2.2.2.1 ⟨z, (hX.2.2.1 z hz).1⟩

-- Precio EXACTO de la salida (0 axiomas): con explicación local y todo
-- contingente físico, negar A2 obliga a negar la agregación infinita J_agg.
theorem sci_brute_price (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (hL : LocalPSR M w0 ST) (hAll : ∀ y, M.Cont w0 y → ST w0 y) (hNo : ¬ M.AxA2 w0) :
    ¬ J_agg M w0 := fun hAgg =>
  hNo ((A2_iff_sing_agg M w0).mpr ⟨fun y hy => match hL y (hAll y hy) hy with
    | ⟨X, hX, _⟩ => ⟨X, hX⟩, hAgg⟩)

-- Y la salida exige INFINITOS contingentes: con universo contingente finito,
-- PSR_fin ya da un fundamento necesario (§33, 0 axiomas).
theorem sci_finite_forces_ground (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (N : NaturalistCommitmentsSci M w0 ST st Chancy)
    (l : List M.D) (hCover : ∀ y, M.Cont w0 y ↔ y ∈ l) :
    ∃ X, M.G w0 X (fun y => y ∈ l) ∧ (∃ x, X x) ∧
      ∀ x, X x → M.NecExConstructive w0 x ∧ ¬ M.Cont w0 x :=
  fin_cover_necessary_ground M w0 ⟨st, nc_stprem M w0 ST st Chancy N.nc |>.2⟩ N.nc.nNoSelf
    N.finAgg l hCover

-- Dilema (clásico): naturalismo científico con todo contingente físico ⇒
-- o se niega la agregación infinita (salida Hume/Carroll, ABIERTA), o hay
-- fundamento natural (v3.9).
theorem sci_dilemma (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (N : NaturalistCommitmentsSci M w0 ST st Chancy)
    (hAll : ∀ y, M.Cont w0 y → ST w0 y) :
    ¬ J_agg M w0 ∨ NaturalGround M w0 ST Chancy := by
  cases Classical.em (J_agg M w0) with
  | inr h => exact Or.inl h
  | inl h =>
    refine Or.inr (natural_ground M w0 ST st Chancy N.nc ((A2_iff_sing_agg M w0).mpr
      ⟨fun y hy => ?_, h⟩))
    cases N.locPSR y (hAll y hy) hy with
    | intro X hX => exact ⟨X, hX.1⟩

-- ============================================================
-- 90. ANOMALÍA DE COMPRESIÓN (conteo exacto en Nat) e IGUALDAD DE CONDICIONES
-- ============================================================
-- Leyes de tamaño ≤ k: hay geomSum (k+1) = 2^(k+1) - 1 descripciones binarias.
-- Sobre 2^n estados, a lo sumo esas describen estados: menos de 2^(k+1).
theorem lawlike_count (dec : Nat → Nat) (n k : Nat) :
    cntB (2 ^ n) (img dec (geomSum (k + 1))) < 2 ^ (k + 1) := by
  have h1 := kolmogorov_counting dec (2 ^ n) (geomSum (k + 1))
  have h2 := descriptions_count (k + 1)
  omega

-- Fracción describible < 2^(k+1-n):  cnt · 2^(n-(k+1)) < 2^n.
theorem lawlike_fraction (dec : Nat → Nat) (n k : Nat) (hk : k + 1 ≤ n) :
    cntB (2 ^ n) (img dec (geomSum (k + 1))) * 2 ^ (n - (k + 1)) < 2 ^ n := by
  have h1 := lawlike_count dec n k
  have h2 : 0 < 2 ^ (n - (k + 1)) := Nat.two_pow_pos _
  have h3 : (cntB (2 ^ n) (img dec (geomSum (k + 1))) + 1) * 2 ^ (n - (k + 1)) ≤
      2 ^ (k + 1) * 2 ^ (n - (k + 1)) := Nat.mul_le_mul_right _ h1
  rw [← Nat.pow_add, Nat.add_sub_of_le hk, Nat.succ_mul] at h3
  omega

-- PASAR DEL CONTEO A LA IMPROBABILIDAD exige una premisa de medida uniforme
-- (`UniformBruteCredence`, §36), NEGABLE: precio "sin medida a priori".
-- TU QUOQUE (theorem2a/2b): el fundamento necesario NO fija qué mundo
-- contingente se da, luego tampoco su legaliformidad. Sin una premisa de
-- SELECCIÓN DE ORDEN SIMPLE, ambas hipótesis dan la MISMA verosimilitud.
-- Aritmética racional exacta: fracción a/b como par (a, b); priors y
-- verosimilitudes son PARÁMETROS.
def PostOdds (p q l m : Nat) : Nat × Nat := (p * l, q * m)
def FracLe (x y : Nat × Nat) : Prop := x.1 * y.2 ≤ y.1 * x.2
def FracLt (x y : Nat × Nat) : Prop := x.1 * y.2 < y.1 * x.2

theorem mul4_comm (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm b c d]

-- Igualdad de condiciones: con la misma verosimilitud (c, N), el orden
-- posterior es EXACTAMENTE el orden previo (la compresión no decide).
theorem equal_footing (p1 q1 p2 q2 c N : Nat) (hc : 0 < c) (hN : 0 < N) :
    FracLe (PostOdds p1 q1 c N) (PostOdds p2 q2 c N) ↔ FracLe (p1, q1) (p2, q2) := by
  show p1 * c * (q2 * N) ≤ p2 * c * (q1 * N) ↔ p1 * q2 ≤ p2 * q1
  rw [mul4_comm p1 c q2 N, mul4_comm p2 c q1 N]
  have hcN : 0 < c * N := Nat.mul_pos hc hN
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h hcN, fun h => Nat.mul_le_mul_right _ h⟩

-- Con priors iguales, la hipótesis cuya PREMISA DE SELECCIÓN da mayor
-- verosimilitud (s/t > c/N) gana. La premisa de selección es explícita y
-- está disponible para cualquiera de las dos hipótesis.
theorem selector_breaks_tie (p q s t c N : Nat) (hp : 0 < p) (hq : 0 < q)
    (h : c * t < s * N) : FracLt (PostOdds p q c N) (PostOdds p q s t) := by
  show p * c * (q * t) < p * s * (q * N)
  rw [mul4_comm p c q t, mul4_comm p s q N]
  exact Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hp hq)

-- Trilema formal (en igualdad de condiciones):
--  (a) sin explicación local (¬LocalPSR);  (b) hecho bruto con agregación
--  infinita negada (`sci_brute_price`) y, SI se acepta medida uniforme y no
--  hay selector, legaliformidad con fracción < 2^(k+1-n) (`lawlike_fraction`)
--  —lo mismo vale para un fundamento sin premisa de selección (tu quoque);
--  (c) fundamento (A2, v3.9). No es un nocaut: (b) sigue abierta.

-- ============================================================
-- 91. CONDICIÓN ÚNICA: ZeroArbitraryBoundary (cero fronteras arbitrarias)
-- ============================================================
-- UNA condición de homogeneidad sobre el espacio de "etapas" (n, v) alcanzables
-- desde w0 y los seres a se (constructivamente necesarios en w0): ninguna etapa
-- ni ningún ser a se se distingue. En toda etapa alcanzable todo ser a se existe
-- (sin frontera modal), y toda pluralidad contingente no vacía de esa etapa tiene
-- fundamento, y todo fundamento suyo es exactamente {x} para CUALQUIER ser a se x
-- (sin parámetro de multiplicidad).
def ZeroArbitraryBoundary (M : Model) (w0 : M.W) : Prop :=
  ∀ x y, M.NecExConstructive w0 x → M.NecExConstructive w0 y → ∀ n v, Reach M n w0 v →
    M.E v y ∧ ∀ Y : M.D → Prop, (∃ y', Y y') → (∀ y', Y y' → M.Cont v y') →
      (∃ X, M.G v X Y) ∧ ∀ X, M.G v X Y → ∀ z, X z ↔ z = x

-- P7 (ClarkeRC) como corolario (0 axiomas).
theorem zab_clarke (M : Model) (w0 : M.W) (h : ZeroArbitraryBoundary M w0) : ClarkeRC M w0 :=
  fun u hu n w v hr hwv _ => (h u u hu hu (n + 1) v (reach_snoc M n w0 w v hr hwv)).1

-- P5 (UniqueNecC) como corolario, con A1 (0 axiomas).
theorem zab_uniqueNec (M : Model) (w0 : M.W) (h : ZeroArbitraryBoundary M w0)
    (hA1 : M.AxA1 w0) : UniqueNecC M w0 := by
  intro x y hx hy
  cases hA1 with
  | intro a ha =>
    have hY : ∀ y', (fun z => z = a) y' → M.Cont w0 y' := fun y' e => by rw [e]; exact ha
    have h1 := (h x y hx hy 0 w0 rfl).2 (fun z => z = a) ⟨a, rfl⟩ hY
    have h2 := (h y x hy hx 0 w0 rfl).2 (fun z => z = a) ⟨a, rfl⟩ hY
    cases h1.1 with
    | intro X hX => exact ((h2.2 X hX x).mp ((h1.2 X hX x).mpr rfl))

-- P5 en su forma original (NoBrute): clásico (NecEx → NecExC es constructivo).
theorem zab_noBrute (M : Model) (w0 : M.W) (h : ZeroArbitraryBoundary M w0)
    (hA1 : M.AxA1 w0) : M.NoBruteNecessaryMultiplicity w0 := by
  intro Y h2 hN
  cases h2 with
  | intro y1 hh => cases hh with
    | intro y2 hh =>
      exact (hh.2.2 (zab_uniqueNec M w0 h hA1 y1 y2 (necExC_of_necEx M w0 y1 (hN y1 hh.1))
        (necExC_of_necEx M w0 y2 (hN y2 hh.2.1)))).elim

-- P6 (DistDownCont) como corolario: usa extensionalidad (propext/funext).
theorem zab_distDown_at (M : Model) (w0 : M.W) (h : ZeroArbitraryBoundary M w0)
    (x : M.D) (hx : M.NecExConstructive w0 x) (n : Nat) (v : M.W) (hr : Reach M n w0 v) :
    DistDownCont M v := by
  intro X Y0 hG hNE hAll
  have hC : ∃ y, M.Cont v y := match hNE with | ⟨y, hy⟩ => ⟨y, hAll y hy⟩
  have hX := (h x x hx hx n v hr).2 (M.Cont v) hC (fun _ h => h)
  have hY := (h x x hx hx n v hr).2 Y0 hNE hAll
  cases hY.1 with
  | intro X' hX' =>
    have e : X' = X := funext fun z => propext ((hY.2 X' hX' z).trans (hX.2 X hG z).symm)
    rw [← e]
    exact hX'

-- Existencia de un ser a se desde el núcleo (0 axiomas, theorem1a).
theorem ase_exists (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ∃ x, M.NecExConstructive w0 x := by
  cases Model.theorem1a_constructive_ground M w0 ax with
  | intro X0 h0 =>
    cases h0.2.1 with
    | intro u hu => exact ⟨u, h0.2.2.1 u hu⟩

-- P10 (ModalPlenitude) como corolario (clásico: NecEx fuerte). Necesita además
-- que lo fundado sea no vacío (`hNEG`, lectura natural de A3; con Cont v vacío
-- un "fundamento del vacío" podría contener cualquier cosa).
theorem zab_plenitude (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0)
    (hNEG : ∀ w X Y, M.G w X Y → ∃ y, Y y)
    (h : ZeroArbitraryBoundary M w0) : ModalPlenitude M w0 := by
  cases ase_exists M w0 ax with
  | intro x hx =>
    intro v hv
    have hr : Reach M 1 w0 v := ⟨v, hv, rfl⟩
    refine ⟨fun Y hNE hAll => ((h x x hx hx 1 v hr).2 Y hNE hAll).1,
      zab_distDown_at M w0 h x hx 1 v hr, fun z hz => ?_⟩
    cases hz with
    | intro X hX =>
      have e : z = x :=
        ((h x x hx hx 1 v hr).2 (M.Cont v) (hNEG v X _ hX.1) (fun _ h => h)).2 X hX.1 z |>.mp hX.2
      rw [e]
      exact necEx_of_C M w0 x hx

-- ---------- ¿Conversa? P5 ∧ P7 ∧ P10 NO implican ZAB (frontera en profundidad 2) ----------
inductive WZ where | z0 | z1 | z2 | z3
inductive DZ where | u | a | b | c

def RZ : WZ → WZ → Prop
  | .z0, .z1 => True
  | .z1, .z2 => True
  | .z2, .z3 => True
  | .z3, .z3 => True
  | _, _ => False

def EZ : WZ → DZ → Prop
  | _, .u => True
  | .z0, .a => True
  | .z1, .b => True
  | .z2, .c => True
  | _, _ => False

def MZab : Model where
  W := WZ
  R := RZ
  D := DZ
  E := EZ
  G := fun v X Y => (v = .z0 ∨ v = .z1) ∧ (∀ x, X x ↔ x = .u) ∧ (∃ y, Y y) ∧
    ∀ y, Y y → EZ v y ∧ y ≠ .u

theorem mzab_u_everywhere (v : WZ) : EZ v .u := by cases v <;> exact trivial

theorem mzab_not_cont_u (v : WZ) : ¬ MZab.Cont v .u := fun h =>
  match h.2 with | ⟨w, _, hn⟩ => hn (mzab_u_everywhere w)

theorem mzab_nec_only_u (x : DZ) (h : MZab.NecEx .z0 x) : x = .u := by
  cases x with
  | u => rfl
  | a => exact (h.2 .z1 trivial).elim
  | b => exact (h.1).elim
  | c => exact (h.1).elim

theorem mzab_separation :
    MZab.AxA1 .z0 ∧ MZab.AxA3 ∧ MZab.NoBruteNecessaryMultiplicity .z0 ∧ ClarkeR MZab .z0 ∧
    ModalPlenitude MZab .z0 ∧ ¬ ZeroArbitraryBoundary MZab .z0 := by
  refine ⟨⟨.a, trivial, .z1, trivial, fun h => h⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro w X Y hG
    refine ⟨⟨.u, (hG.2.1 .u).mpr rfl⟩, fun x hx => ?_, fun y hy => (hG.2.2.2 y hy).1,
      fun x hx hy => (hG.2.2.2 x hy).2 ((hG.2.1 x).mp hx)⟩
    rw [(hG.2.1 x).mp hx]
    exact mzab_u_everywhere w
  · intro Y h2 hN
    cases h2 with
    | intro y1 h => cases h with
      | intro y2 h =>
        exfalso
        apply h.2.2
        rw [mzab_nec_only_u y1 (hN y1 h.1), mzab_nec_only_u y2 (hN y2 h.2.1)]
  · intro z hz n w v _ _ _
    rw [mzab_nec_only_u z hz]
    exact mzab_u_everywhere v
  · intro v hv
    have e : v = .z1 := by
      cases v with
      | z1 => rfl
      | z0 => exact hv.elim
      | z2 => exact hv.elim
      | z3 => exact hv.elim
    subst e
    refine ⟨fun Y hNE hAll => ⟨fun x => x = .u, Or.inr rfl, fun _ => Iff.rfl, hNE,
        fun y hy => ⟨(hAll y hy).1, fun e => by rw [e] at hy; exact mzab_not_cont_u _ (hAll _ hy)⟩⟩,
      fun X Y0 hG hNE hAll => ⟨hG.1, hG.2.1, hNE,
        fun y hy => ⟨(hAll y hy).1, fun e => by rw [e] at hy; exact mzab_not_cont_u _ (hAll _ hy)⟩⟩,
      fun x hx => ?_⟩
    cases hx with
    | intro X hX =>
      rw [(hX.1.2.1 x).mp hX.2]
      exact ⟨trivial, fun v _ => mzab_u_everywhere v⟩
  · intro h
    have hu : MZab.NecExConstructive .z0 .u := ⟨trivial, fun v _ hn => hn (mzab_u_everywhere v)⟩
    cases ((h .u .u hu hu 2 .z2 ⟨.z1, trivial, .z2, trivial, rfl⟩).2 (fun y => y = .c) ⟨.c, rfl⟩
        (fun y hy => by rw [hy]; exact ⟨trivial, .z3, trivial, fun h => h⟩)).1 with
    | intro X hX =>
      cases hX.1 with
      | inl e => cases e
      | inr e => cases e

-- ---------- ZAB vale en M3 (luego NO implica P11: `fg_mut_P11`) ----------
theorem m3_ase_only_u (x : D3) (h : M3.NecExConstructive .w0 x) : x = .u := by
  cases x with
  | u => rfl
  | a => exact (h.2 .w2 trivial (fun h => h)).elim
  | b => exact (h.2 .w1 trivial (fun h => h)).elim

theorem m3_zab : ZeroArbitraryBoundary M3 .w0 := by
  intro x y hx hy n v _
  rw [m3_ase_only_u x hx, m3_ase_only_u y hy]
  refine ⟨by cases v <;> exact trivial, fun Y hNE hAll => ⟨⟨fun z => z = .u, fun _ => Iff.rfl, hNE,
    fun y' hy' => ⟨(hAll y' hy').1, fun e => by rw [e] at hy'; exact m3_not_cont_u v (hAll _ hy')⟩⟩,
    fun X hX z => hX.1 z⟩⟩

theorem zab_not_P11 :
    ZeroArbitraryBoundary M3 .w0 ∧ ¬ LimitRequiresExternalDep M3 .w0 :=
  ⟨m3_zab, fg_mut_P11.2.2.1⟩

-- ---------- ZAB falla en McEar (frontera modal en w1) ----------
theorem mcear_not_zab : ¬ ZeroArbitraryBoundary MMcEar .w0 := by
  intro h
  have hu : MMcEar.NecExConstructive .w0 .u := ⟨trivial, fun v _ hn => by cases v <;> exact hn trivial⟩
  cases ((h .u .u hu hu 1 .w1 ⟨.w1, trivial, rfl⟩).2 (fun y => y = .a) ⟨.a, rfl⟩
      (fun y hy => by rw [hy]; exact ⟨trivial, .w2, trivial, fun h => h⟩)).1 with
  | intro X hX => exact W3.noConfusion hX.1

-- ============================================================
-- 92. PISO 3 SIN PETICIÓN DE PRINCIPIO
-- ============================================================
-- (a) Diagnóstico: el `CanBring` de v3.10 es TRIVIAL en v = w0: cualquier p
-- verdadera en w0 (incluso necesaria) "está en el poder" de la fuente única.
theorem old_canBring_trivial (M : Model) (w0 : M.W) (u : M.D) (hE : M.E w0 u)
    (hS : SoleSource M w0 u) : ∀ p : M.W → Prop, p w0 → CanBring M w0 u p :=
  fun _ hp => ⟨w0, Or.inl rfl, hp, hE, hS⟩

-- ...luego el viejo PracticalKnowledge "regalaba" el conocimiento de la verdad
-- necesaria trivial (petitio principii). 0 axiomas.
theorem old_pk_gives_necessary (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Ag : (M.D → Prop) → Prop) (X : M.D → Prop) (u : M.D) (hAg : Ag X) (hX : X u)
    (hE : M.E w0 u) (hS : SoleSource M w0 u) (hPK : PracticalKnowledge M w0 K Ag) :
    K w0 u (fun _ => True) :=
  hPK X u _ hAg hX trivial (old_canBring_trivial M w0 u hE hS _ trivial)

-- (b) Control contrafáctico REAL: u co-fundamenta contingentes Y que bastan
-- para p en toda alternativa (incluida w0), y p FALLA en alguna alternativa.
def BringsAbout (M : Model) (w0 : M.W) (u : M.D) (p : M.W → Prop) : Prop :=
  ∃ Y : M.D → Prop, (∃ y, Y y) ∧ (∀ y, Y y → M.Cont w0 y) ∧ (∃ X, M.G w0 X Y ∧ X u) ∧
    (∀ v, (v = w0 ∨ M.R w0 v) → M.JointEx v Y → p v) ∧ ∃ v, M.R w0 v ∧ ¬ p v

theorem bringsAbout_true (M : Model) (w0 : M.W) (u : M.D) (p : M.W → Prop)
    (h : BringsAbout M w0 u p) : p w0 :=
  match h with | ⟨_, _, hC, _, hP, _⟩ => hP w0 (Or.inl rfl) (fun y hy => (hC y hy).1)

-- Excluye verdades necesarias (0 axiomas).
theorem bringsAbout_not_necessary (M : Model) (w0 : M.W) (u : M.D) (p : M.W → Prop)
    (h : BringsAbout M w0 u p) : ¬ ∀ v, M.R w0 v → p v :=
  fun hAll => match h with | ⟨_, _, _, _, _, v, hv, hn⟩ => hn (hAll v hv)

-- Verdades contingentes fijadas por contingentes de w0.
def SettledByCont (M : Model) (w0 : M.W) (p : M.W → Prop) : Prop :=
  ∃ Y : M.D → Prop, (∃ y, Y y) ∧ (∀ y, Y y → M.Cont w0 y) ∧
    (∀ v, (v = w0 ∨ M.R w0 v) → M.JointEx v Y → p v) ∧ ∃ v, M.R w0 v ∧ ¬ p v

-- Omnisciencia RESTRINGIDA (honesta): conoce toda verdad contingente fijada por
-- contingentes. No se afirma conocimiento de verdades necesarias.
def OmniscientC (M : Model) (K : M.W → M.D → (M.W → Prop) → Prop) (w0 : M.W) (u : M.D) : Prop :=
  ∀ p, SettledByCont M w0 p → K w0 u p

-- Premisa puente nueva (negable): un agente conoce lo que REALMENTE produce.
def PracticalKnowledge2 (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Agential : (M.D → Prop) → Prop) : Prop :=
  ∀ X x p, Agential X → X x → BringsAbout M w0 x p → K w0 x p

theorem brings_of_sole (M : Model) (w0 : M.W) (u : M.D) (hS : SoleSource M w0 u)
    (p : M.W → Prop) (h : SettledByCont M w0 p) : BringsAbout M w0 u p :=
  match h with
  | ⟨Y, hNE, hC, hP, hF⟩ => match hS Y hNE hC with
    | ⟨X, hX⟩ => ⟨Y, hNE, hC, ⟨X, hX.1, (hX.2 u).mpr rfl⟩, hP, hF⟩

-- Suficiencia (0 axiomas).
theorem omniscientC_of_pk2 (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Ag : (M.D → Prop) → Prop) (X : M.D → Prop) (u : M.D) (hAg : Ag X) (hX : X u)
    (hS : SoleSource M w0 u) (hPK : PracticalKnowledge2 M w0 K Ag) : OmniscientC M K w0 u :=
  fun p hp => hPK X u p hAg hX (brings_of_sole M w0 u hS p hp)

def CostPK2 (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Ag : (M.D → Prop) → Prop) : Prop :=
  ∃ X x p, Ag X ∧ X x ∧ BringsAbout M w0 x p ∧ ¬ K w0 x p

theorem pk2_cost (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Ag : (M.D → Prop) → Prop) (h : ¬ PracticalKnowledge2 M w0 K Ag) : CostPK2 M w0 K Ag :=
  Classical.byContradiction fun hc => h fun X x p hA hX hB =>
    Classical.byContradiction fun hk => hc ⟨X, x, p, hA, hX, hB, hk⟩

-- (c) Base informacional MÍNIMA de selección (Theorem 2c): un poder
-- indeterminista no azaroso discrimina el resultado actual de una alternativa
-- en la que el agente sigue existiendo. ETIQUETA HONESTA: esto NO es mente ni
-- omnisciencia; es sólo un predicado discriminante sobre mundos. 0 axiomas.
def SelectionBasis (M : Model) (w0 : M.W) (u : M.D) : Prop :=
  ∃ d : M.W → Prop, d w0 ∧ ∃ v, M.R w0 v ∧ M.E v u ∧ ¬ d v

theorem selection_basis_of_power (M : Model) (w0 : M.W) (X : M.D → Prop) (u : M.D)
    (hP : M.IndeterministicPower w0 X (M.Cont w0)) (hX : X u) : SelectionBasis M w0 u :=
  match hP with
  | ⟨_, v, hv, hXv, hnC⟩ => ⟨fun w => M.JointEx w (M.Cont w0), fun _ h => h.1, v, hv, hXv u hX, hnC⟩

-- La base de selección NO da conocimiento: el Creador ciego la tiene y viola PK2.
theorem selection_not_knowledge :
    SelectionBasis M3 .w0 .u ∧ ¬ PracticalKnowledge2 M3 .w0 (fun _ _ _ => False) AgM3 := by
  refine ⟨⟨fun w => E3 w .a, trivial, .w2, trivial, trivial, fun h => h⟩, fun h => ?_⟩
  exact h (fun x => x = .u) .u (fun w => E3 w .a) rfl rfl
    ⟨fun y => y = .a, ⟨.a, rfl⟩, fun y hy => by rw [hy]; exact m3_cont_a,
     ⟨fun x => x = .u, ⟨fun _ => Iff.rfl, ⟨.a, rfl⟩,
       fun y hy => by rw [hy]; exact ⟨trivial, fun e => D3.noConfusion e⟩⟩, rfl⟩,
     fun v _ hJ => hJ .a rfl, .w2, trivial, fun h => h⟩

-- ============================================================
-- 93. PISO 4: TEORÍA PRIVATIVA DEL MAL y asimetría frente a Law
-- ============================================================
-- p es privación de un bien: p vale exactamente donde falta un bien g.
def Privation {W : Type} (Good : (W → Prop) → Prop) (p : W → Prop) : Prop :=
  ∃ g, Good g ∧ ∀ w, p w ↔ ¬ g w

-- Teoría privativa (premisa NEGABLE): todo mal es privación de un bien; el ser
-- (plenitud, `fun _ => True`) es bueno; todo mal es real en algún mundo.
structure PrivativeTheory {W : Type} (Good Bad : (W → Prop) → Prop) : Prop where
  priv : ∀ p, Bad p → Privation Good p
  top : Good (fun _ => True)
  real : ∀ p, Bad p → ∃ w, p w

-- ASIMETRÍA (0 axiomas): la teoría privativa NO admite su espejo. No puede
-- ser a la vez que el mal sea privación del bien y el bien privación del mal.
theorem law_symmetry_broken {W : Type} (Good Bad : (W → Prop) → Prop)
    (h : PrivativeTheory Good Bad) : ¬ PrivativeTheory Bad Good := by
  intro hs
  cases h.priv _ hs.top with
  | intro g hg =>
    cases hs.real g hg.1 with
    | intro w hw => exact (hg.2 w).mp trivial hw

-- Carencia: depender de algo o tener límite.
def Lacks (M : Model) (w0 : M.W) (x : M.D) : Prop :=
  (∃ Z, M.G w0 Z (fun y => y = x)) ∨ ¬ Unlimited M w0 x

-- Premisa de teoría de la acción (NEUTRA respecto de Bien/Mal: sólo habla de
-- privación): un agente sin carencia no tiene como fin una pura privación.
def EndsPositive (M : Model) (w0 : M.W) (Good : (M.W → Prop) → Prop)
    (Wills : M.W → M.D → (M.W → Prop) → Prop) : Prop :=
  ∀ x p, Wills w0 x p → ¬ Privation Good p ∨ Lacks M w0 x

theorem not_lacks_of_fg (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Ch Ag : (M.D → Prop) → Prop) (u : M.D) (h : FirstGround M w0 ST Ch Ag u) :
    ¬ Lacks M w0 u := fun hl =>
  match hl with
  | Or.inl ⟨Z, hZ⟩ => h.2.2.2.1 Z hZ
  | Or.inr hn => hn h.2.2.1

-- Suficiencia (0 axiomas).
theorem good_of_privative (M : Model) (w0 : M.W) (Good Bad : (M.W → Prop) → Prop)
    (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D) (hP : PrivativeTheory Good Bad)
    (hE : EndsPositive M w0 Good Wills) (hNL : ¬ Lacks M w0 u) : PerfectlyGood M w0 Bad Wills u :=
  fun p hw hb => match hE u p hw with
    | Or.inl h => h (hP.priv p hb)
    | Or.inr h => hNL h

def MaximallyEvil (M : Model) (w0 : M.W) (Bad : (M.W → Prop) → Prop)
    (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D) : Prop :=
  (∃ p, Bad p) ∧ ∀ p, Bad p → Wills w0 u p

-- Bajo la teoría privativa, un ser sin carencia no puede ser máximamente malo.
theorem maximally_evil_contradicts_aseity (M : Model) (w0 : M.W) (Good Bad : (M.W → Prop) → Prop)
    (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D) (hP : PrivativeTheory Good Bad)
    (hE : EndsPositive M w0 Good Wills) (hNL : ¬ Lacks M w0 u) :
    ¬ MaximallyEvil M w0 Bad Wills u := fun hM =>
  match hM with
  | ⟨⟨p, hb⟩, h⟩ => good_of_privative M w0 Good Bad Wills u hP hE hNL p (h p hb) hb

-- ---------- Mutante de Law: SIN teoría privativa vuelve la simetría ----------
-- Teoría espejo en M3: el BIEN es privación del mal (lo bueno = "no w0").
def GoodM : (W3 → Prop) → Prop := fun p => ∀ w, p w ↔ w ≠ .w0
def BadM : (W3 → Prop) → Prop := fun p => (∀ w, p w) ∨ (∀ w, p w ↔ w = .w0)
def WillsBadM : W3 → D3 → (W3 → Prop) → Prop := fun _ _ p => BadM p
def WillsTop : W3 → D3 → (W3 → Prop) → Prop := fun _ _ p => ∀ w, p w

theorem badM_w0 (p : W3 → Prop) (h : BadM p) : p .w0 := by
  cases h with
  | inl h => exact h .w0
  | inr h => exact (h .w0).mpr rfl

theorem mirror_theory : PrivativeTheory BadM GoodM :=
  ⟨fun _ hp => ⟨fun w => w = .w0, Or.inr fun _ => Iff.rfl, hp⟩, Or.inl fun _ => trivial,
   fun _ hp => ⟨.w1, (hp .w1).mpr fun e => W3.noConfusion e⟩⟩

theorem m3_not_lacks_u : ¬ Lacks M3 .w0 .u := fun hl =>
  match hl with
  | Or.inl ⟨Z, hZ⟩ => m3_uncaused_u Z hZ
  | Or.inr hn => hn fun _ v _ => by cases v <;> exact trivial

theorem law_mirror_consistent :
    PrivativeTheory BadM GoodM ∧ ¬ PrivativeTheory GoodM BadM ∧
    EndsPositive M3 .w0 BadM WillsBadM ∧ ¬ Lacks M3 .w0 .u ∧
    MaximallyEvil M3 .w0 BadM WillsBadM .u ∧ ¬ PerfectlyGood M3 .w0 BadM WillsBadM .u := by
  refine ⟨mirror_theory, law_symmetry_broken BadM GoodM mirror_theory, ?_, m3_not_lacks_u,
    ⟨⟨_, Or.inl fun _ => trivial⟩, fun _ h => h⟩,
    fun h => h (fun _ => True) (Or.inl fun _ => trivial) (Or.inl fun _ => trivial)⟩
  intro x p hp
  refine Or.inl fun hpr => ?_
  cases hpr with
  | intro b hb => exact (hb.2 .w0).mp (badM_w0 p hp) (badM_w0 b hb.1)

-- Precio de la teoría privativa: quien la niega (mal primario/positivo) recupera
-- la simetría de Law (`law_mirror_consistent`).
def CostPriv {W : Type} (Good Bad : (W → Prop) → Prop) : Prop := ¬ PrivativeTheory Good Bad
def CostEnds (M : Model) (w0 : M.W) (Good : (M.W → Prop) → Prop)
    (Wills : M.W → M.D → (M.W → Prop) → Prop) : Prop :=
  ∃ x p, Wills w0 x p ∧ Privation Good p ∧ ¬ Lacks M w0 x

theorem ends_cost (M : Model) (w0 : M.W) (Good : (M.W → Prop) → Prop)
    (Wills : M.W → M.D → (M.W → Prop) → Prop) (h : ¬ EndsPositive M w0 Good Wills) :
    CostEnds M w0 Good Wills :=
  Classical.byContradiction fun hc => h fun x p hw =>
    Classical.byContradiction fun hn =>
      hc ⟨x, p, hw, Classical.byContradiction fun h1 => hn (Or.inl h1),
        fun h2 => hn (Or.inr h2)⟩

-- ============================================================
-- 94. TEOREMA MAESTRO v3.11 (premisas reducidas: 10 en vez de 13)
-- ============================================================
-- P5, P6, P7 y P10 YA NO son premisas: se derivan de ZAB (§91).
-- P11 queda fuera (no se deriva de ZAB: `zab_not_P11`), y el perfil v3.11 no
-- incluye "sin tope cardinal".
structure Premises311 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) : Prop where
  p1 : M.AxA3
  p2 : M.AxA2 w0
  p3 : STPrem M w0 ST st
  p4 : GDG M w0
  p8 : Dichotomy M w0 Chancy Agential
  p9 : ChanceNeedsST M w0 ST Chancy
  zab : ZeroArbitraryBoundary M w0
  pk : PracticalKnowledge2 M w0 K Agential
  priv : PrivativeTheory Good Bad
  ends : EndsPositive M w0 Good Wills

def Profile311 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D) : Prop :=
  FirstGround M w0 ST Chancy Agential u ∧ Omnipotent M w0 u ∧ OmniscientC M K w0 u ∧
  PerfectlyGood M w0 Bad Wills u

theorem primitivesC_of_311 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (P : Premises311 M w0 ST st Chancy Agential K Good Bad Wills) :
    PrimitivesC M w0 ST st Chancy Agential := by
  have ax : M.CoreAxioms w0 := ⟨⟨st, P.p3.2⟩, P.p2, P.p1⟩
  cases ase_exists M w0 ax with
  | intro x hx =>
    exact ⟨P.p1, P.p2, P.p3, P.p4, zab_uniqueNec M w0 P.zab ⟨st, P.p3.2⟩,
      zab_distDown_at M w0 P.zab x hx 0 w0 rfl, zab_clarke M w0 P.zab, P.p8, P.p9⟩

-- Sin `Classical.choice` (sólo extensionalidad, por P6 derivado).
theorem supreme311_theorem (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (P : Premises311 M w0 ST st Chancy Agential K Good Bad Wills) :
    ∃ u, Profile311 M w0 ST Chancy Agential K Bad Wills u ∧
      ∀ v, Profile311 M w0 ST Chancy Agential K Bad Wills v → v = u := by
  cases first_ground_theorem_dn M w0 ST st Chancy Agential
      (primitivesC_of_311 M w0 ST st Chancy Agential K Good Bad Wills P) with
  | intro u hu =>
    have hU := necExC_of_necEx M w0 u hu.1.1
    have hS : SoleSource M w0 u := hu.1.2.2.2.2.2.2.1
    have hOm : Omnipotent M w0 u := (omnipotent_iff_modal M w0 u).mpr
      ⟨⟨hu.1.1.1, hS⟩, fun v hv =>
        ⟨(P.zab u u hU hU 1 v ⟨v, hv, rfl⟩).1, fun Y hNE hAll =>
          match (P.zab u u hU hU 1 v ⟨v, hv, rfl⟩).2 Y hNE hAll with
          | ⟨⟨X, hX⟩, hall⟩ => ⟨X, hX, hall X hX⟩⟩⟩
    have hK : OmniscientC M K w0 u :=
      match hu.1.2.2.2.2.2.2.2.2.2 with
      | ⟨X, _, hXu, hAg, _⟩ => omniscientC_of_pk2 M w0 K Agential X u hAg ((hXu u).mpr rfl) hS P.pk
    exact ⟨u, ⟨hu.1, hOm, hK, good_of_privative M w0 Good Bad Wills u P.priv P.ends
      (not_lacks_of_fg M w0 ST Chancy Agential u hu.1)⟩, fun v hv => hu.2 v hv.1⟩

-- Coste explícito de negar ZAB: un ser a se y una etapa alcanzable con frontera.
def CostZAB (M : Model) (w0 : M.W) : Prop :=
  ∃ x y n v, M.NecExConstructive w0 x ∧ M.NecExConstructive w0 y ∧ Reach M n w0 v ∧
    (¬ M.E v y ∨ ∃ Y : M.D → Prop, (∃ y', Y y') ∧ (∀ y', Y y' → M.Cont v y') ∧
      ((∀ X, ¬ M.G v X Y) ∨ ∃ X, M.G v X Y ∧ ¬ ∀ z, X z ↔ z = x))

theorem zab_cost (M : Model) (w0 : M.W) (h : ¬ ZeroArbitraryBoundary M w0) : CostZAB M w0 := by
  apply Classical.byContradiction
  intro hc
  apply h
  intro x y hx hy n v hr
  refine ⟨Classical.byContradiction fun hE => hc ⟨x, y, n, v, hx, hy, hr, Or.inl hE⟩,
    fun Y hNE hAll => ⟨Classical.byContradiction fun hG =>
      hc ⟨x, y, n, v, hx, hy, hr, Or.inr ⟨Y, hNE, hAll, Or.inl fun X hX => hG ⟨X, hX⟩⟩⟩,
    fun X hX => Classical.byContradiction fun hX' =>
      hc ⟨x, y, n, v, hx, hy, hr, Or.inr ⟨Y, hNE, hAll, Or.inr ⟨X, hX, hX'⟩⟩⟩⟩⟩

-- ENCIERRO v3.11: negar el perfil cuesta uno de 10 precios.
theorem encierro_v311 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (hNo : ¬ ∃ u, Profile311 M w0 ST Chancy Agential K Bad Wills u ∧
      ∀ v, Profile311 M w0 ST Chancy Agential K Bad Wills v → v = u) :
    CostA3 M ∨ CostA2 M w0 ∨ CostST M w0 ST st ∨ CostGDG M w0 ∨
    CostDic M w0 Chancy Agential ∨ CostCh M w0 ST Chancy ∨ CostZAB M w0 ∨
    CostPK2 M w0 K Agential ∨ CostPriv Good Bad ∨ CostEnds M w0 Good Wills := by
  apply Classical.byContradiction
  intro hC
  apply hNo
  apply supreme311_theorem M w0 ST st Chancy Agential K Good Bad Wills
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Classical.byContradiction fun h => hC (Or.inl (a3_cost M h))
  · exact Classical.byContradiction fun h => hC (Or.inr (Or.inl (a2_cost M w0 h)))
  · exact Classical.byContradiction fun h =>
      hC (Or.inr (Or.inr (Or.inl (st_cost M w0 ST st h))))
  · exact Classical.byContradiction fun h =>
      hC (Or.inr (Or.inr (Or.inr (Or.inl (gdg_cost M w0 h)))))
  · exact Classical.byContradiction fun h =>
      hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dic_cost M w0 Chancy Agential h))))))
  · exact Classical.byContradiction fun h =>
      hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ch_cost M w0 ST Chancy h)))))))
  · exact Classical.byContradiction fun h =>
      hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (zab_cost M w0 h))))))))
  · exact Classical.byContradiction fun h =>
      hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (pk2_cost M w0 K Agential h)))))))))
  · exact Classical.byContradiction fun h =>
      hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Classical.byContradiction fun h =>
      hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (ends_cost M w0 Good Wills h))))))))))

-- ============================================================
-- 95. CONSISTENCIA CONJUNTA (valores NO triviales) y TABLA DE MUTANTES v3.11
-- ============================================================
-- Valores en M3: bienes = {plenitud, "no w1"}; mal = privación "w1".
def GoodP : (W3 → Prop) → Prop := fun g => (∀ w, g w) ∨ (∀ w, g w ↔ w ≠ .w1)
def BadP : (W3 → Prop) → Prop := fun p => ∀ w, p w ↔ w = .w1

theorem goodP_w0 (g : W3 → Prop) (h : GoodP g) : g .w0 := by
  cases h with
  | inl h => exact h .w0
  | inr h => exact (h .w0).mpr fun e => W3.noConfusion e

theorem privative_P : PrivativeTheory GoodP BadP := by
  refine ⟨fun p hp => ⟨fun w => w ≠ .w1, Or.inr fun _ => Iff.rfl, fun w => ?_⟩,
    Or.inl fun _ => trivial, fun p hp => ⟨.w1, (hp .w1).mpr rfl⟩⟩
  rw [hp w]
  cases w with
  | w1 => exact ⟨fun _ hne => hne rfl, fun _ => rfl⟩
  | w0 => exact ⟨fun e => W3.noConfusion e, fun h => (h fun e => W3.noConfusion e).elim⟩
  | w2 => exact ⟨fun e => W3.noConfusion e, fun h => (h fun e => W3.noConfusion e).elim⟩

theorem endsP_top : EndsPositive M3 .w0 GoodP WillsTop := fun _ _ hp =>
  Or.inl fun hpr => match hpr with
    | ⟨g, hg, he⟩ => (he .w0).mp (hp .w0) (goodP_w0 g hg)

theorem m3_pk2_truth : PracticalKnowledge2 M3 .w0 (KTruth M3) AgM3 :=
  fun _ x p _ _ hb => bringsAbout_true M3 .w0 x p hb

theorem supreme311_consistent :
    Premises311 M3 .w0 ST_a .a ChM3 AgM3 (KTruth M3) GoodP BadP WillsTop ∧
    (∃ p, BadP p) ∧ (∃ p, WillsTop .w0 .u p) ∧
    ∃ z, Profile311 M3 .w0 ST_a ChM3 AgM3 (KTruth M3) BadP WillsTop z := by
  have P : Premises311 M3 .w0 ST_a .a ChM3 AgM3 (KTruth M3) GoodP BadP WillsTop :=
    ⟨m3_core.A3, m3_core.A2, m3_stprem_a, m3_gdg, m3_dichotomy, fun _ h => h, m3_zab,
     m3_pk2_truth, privative_P, endsP_top⟩
  refine ⟨P, ⟨fun w => w = .w1, fun _ => Iff.rfl⟩, ⟨fun _ => True, fun _ => trivial⟩, ?_⟩
  cases supreme311_theorem M3 .w0 ST_a .a ChM3 AgM3 (KTruth M3) GoodP BadP WillsTop P with
  | intro z hz => exact ⟨z, hz.1⟩

-- Valores triviales por defecto para las filas (bien = plenitud, sin males).
def GoodTop (M : Model) : (M.W → Prop) → Prop := fun p => ∀ w, p w

theorem priv_trivial (M : Model) : PrivativeTheory (GoodTop M) (BadNone M) :=
  ⟨fun _ h => h.elim, fun _ => trivial, fun _ h => h.elim⟩

theorem ends_none (M : Model) (w0 : M.W) (Good : (M.W → Prop) → Prop) :
    EndsPositive M w0 Good (WillsNone M) := fun _ _ h => h.elim

theorem pk2_truth (M : Model) (w0 : M.W) (Ag : (M.D → Prop) → Prop) :
    PracticalKnowledge2 M w0 (KTruth M) Ag := fun _ x p _ _ hb => bringsAbout_true M w0 x p hb

theorem no_profile311_of_no_fg (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Ch Ag : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (h : ¬ ∃ z, FirstGround M w0 ST Ch Ag z) : ¬ ∃ z, Profile311 M w0 ST Ch Ag K Bad Wills z :=
  fun ⟨z, hz⟩ => h ⟨z, hz.1⟩

theorem ma3_zab : ZeroArbitraryBoundary MA3 .w0 := by
  intro x y hx hy n v _
  have ex : ∀ z : D3, MA3.NecExConstructive .w0 z → z = .u := fun z hz => by
    cases z with
    | u => rfl
    | a => exact (hz.2 .w2 trivial (fun h => h)).elim
    | b => exact (hz.2 .w1 trivial (fun h => h)).elim
  rw [ex x hx, ex y hy]
  exact ⟨by cases v <;> exact trivial, fun Y hNE _ => ⟨⟨fun z => z = .u, fun _ => Iff.rfl, hNE⟩,
    fun X hX => hX.1⟩⟩

theorem mgd_zab : ZeroArbitraryBoundary MGd .w0 := by
  intro x y hx hy n v _
  have ex : ∀ z : DK, MGd.NecExConstructive .w0 z → z = .u := fun z hz => by
    cases z with
    | u => rfl
    | c => exact (hz.2 .w1 trivial (fun h => h)).elim
    | k => exact (hz.2 .w1 trivial (fun h => h)).elim
  rw [ex x hx, ex y hy]
  refine ⟨by cases v <;> exact trivial, fun Y hNE hAll => ?_⟩
  cases v with
  | w1 =>
    exfalso
    cases hNE with
    | intro y' hy' =>
      have hc := hAll y' hy'
      cases y' with
      | u => cases hc.2 with | intro v' hv' => cases v' <;> exact hv'.2 trivial
      | c => exact hc.1
      | k => exact hc.1
  | w0 =>
    refine ⟨⟨fun z => z = .u, rfl, Or.inl ⟨fun _ => Iff.rfl, hNE, fun y' hy' e => ?_⟩⟩,
      fun X hX z => ?_⟩
    · rw [e] at hy'
      exact mgd_not_cont_u (hAll _ hy')
    · cases hX.2 with
      | inl h => exact h.1 z
      | inr h => exact (mgd_not_cont_u (hAll _ ((h.2 .u).mpr rfl))).elim

theorem carroll_dic : Dichotomy M_Carroll_Local .w0 ChAll (fun _ => False) := by
  intro X hX
  exfalso
  cases hX.1.2 with
  | intro l hl =>
    have hm := (hl.2.1 (listSum l + 1)).mp ⟨trivial, .w1, trivial, fun h => h⟩
    exact Nat.not_succ_le_self _ (mem_le_listSum l _ hm)

theorem carroll_zab : ZeroArbitraryBoundary M_Carroll_Local .w0 :=
  fun _ _ hx => (hx.2 .w1 trivial (fun h => h)).elim

theorem endsM_top : EndsPositive M3 .w0 GoodM WillsTop := fun _ _ hp =>
  Or.inl fun hpr => match hpr with
    | ⟨_, hg, he⟩ => (he .w1).mp (hp .w1) ((hg .w1).mpr fun e => W3.noConfusion e)

def WillsBadP : W3 → D3 → (W3 → Prop) → Prop := fun _ _ p => BadP p

theorem settled_a : SettledByCont M3 .w0 (fun w => E3 w .a) :=
  ⟨fun y => y = .a, ⟨.a, rfl⟩, fun y hy => by rw [hy]; exact m3_cont_a,
   fun _ _ hJ => hJ .a rfl, .w2, trivial, fun h => h⟩

theorem s311_mut_A3 :
    ¬ MA3.AxA3 ∧
    MA3.AxA2 .w0 ∧
    STPrem MA3 .w0 ST_a .a ∧
    GDG MA3 .w0 ∧
    Dichotomy MA3 .w0 ChM3 AgM3 ∧
    ChanceNeedsST MA3 .w0 ST_a ChM3 ∧
    ZeroArbitraryBoundary MA3 .w0 ∧
    PracticalKnowledge2 MA3 .w0 (KTruth MA3) AgM3 ∧
    PrivativeTheory (GoodTop MA3) (BadNone MA3) ∧
    EndsPositive MA3 .w0 (GoodTop MA3) (WillsNone MA3) ∧
    ¬ ∃ z, Profile311 MA3 .w0 ST_a ChM3 AgM3 (KTruth MA3) (BadNone MA3) (WillsNone MA3) z :=
  ⟨fg_mut_A3.1,
   fg_mut_A3.2.1,
   fg_mut_A3.2.2.1,
   fg_mut_A3.2.2.2.1,
   fg_mut_A3.2.2.2.2.2.2.2.1,
   fg_mut_A3.2.2.2.2.2.2.2.2.1,
   ma3_zab,
   pk2_truth MA3 .w0 _,
   priv_trivial MA3,
   ends_none MA3 .w0 _,
   no_profile311_of_no_fg MA3 .w0 ST_a ChM3 AgM3 _ _ _ fg_mut_A3.2.2.2.2.2.2.2.2.2⟩

theorem s311_mut_A2 :
    M_Carroll_Local.AxA3 ∧
    ¬ M_Carroll_Local.AxA2 .w0 ∧
    STPrem M_Carroll_Local .w0 ST_all (0 : Nat) ∧
    GDG M_Carroll_Local .w0 ∧
    Dichotomy M_Carroll_Local .w0 ChAll (fun _ => False) ∧
    ChanceNeedsST M_Carroll_Local .w0 ST_all ChAll ∧
    ZeroArbitraryBoundary M_Carroll_Local .w0 ∧
    PracticalKnowledge2 M_Carroll_Local .w0 (KTruth M_Carroll_Local) (fun _ => False) ∧
    PrivativeTheory (GoodTop M_Carroll_Local) (BadNone M_Carroll_Local) ∧
    EndsPositive M_Carroll_Local .w0 (GoodTop M_Carroll_Local) (WillsNone M_Carroll_Local) ∧
    ¬ ∃ z, Profile311 M_Carroll_Local .w0 ST_all ChAll (fun _ => False) (KTruth M_Carroll_Local) (BadNone M_Carroll_Local) (WillsNone M_Carroll_Local) z :=
  ⟨fin_psr_not_enough.2.2.1,
   fin_psr_not_enough.2.2.2.2,
   nc_stprem M_Carroll_Local .w0 ST_all (0 : Nat) ChAll carroll_nc,
   carroll_gdg,
   carroll_dic,
   fun _ h => h,
   carroll_zab,
   pk2_truth M_Carroll_Local .w0 _,
   priv_trivial M_Carroll_Local,
   ends_none M_Carroll_Local .w0 _,
   fun ⟨_, hz⟩ => fin_psr_not_enough.2.2.2.1 ⟨_, hz.1.1⟩⟩

theorem s311_mut_ST :
    M3.AxA3 ∧
    M3.AxA2 .w0 ∧
    ¬ STPrem M3 .w0 ST_m3 .a ∧
    GDG M3 .w0 ∧
    Dichotomy M3 .w0 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) AgM3 ∧
    ChanceNeedsST M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) ∧
    ZeroArbitraryBoundary M3 .w0 ∧
    PracticalKnowledge2 M3 .w0 (KTruth M3) AgM3 ∧
    PrivativeTheory (GoodTop M3) (BadNone M3) ∧
    EndsPositive M3 .w0 (GoodTop M3) (WillsNone M3) ∧
    ¬ ∃ z, Profile311 M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) AgM3 (KTruth M3) (BadNone M3) (WillsNone M3) z :=
  ⟨fg_mut_ST.1,
   fg_mut_ST.2.1,
   fg_mut_ST.2.2.1,
   fg_mut_ST.2.2.2.1,
   fg_mut_ST.2.2.2.2.2.2.2.1,
   fg_mut_ST.2.2.2.2.2.2.2.2.1,
   m3_zab,
   pk2_truth M3 .w0 _,
   priv_trivial M3,
   ends_none M3 .w0 _,
   no_profile311_of_no_fg M3 .w0 ST_m3 (fun X => ∃ x, X x ∧ ST_m3 .w0 x) AgM3 _ _ _ fg_mut_ST.2.2.2.2.2.2.2.2.2⟩

theorem s311_mut_GDG :
    MGd.AxA3 ∧
    MGd.AxA2 .w0 ∧
    STPrem MGd .w0 ST_c .c ∧
    ¬ GDG MGd .w0 ∧
    Dichotomy MGd .w0 (fun X => ∃ x, X x ∧ ST_c .w0 x) (fun X => X .u) ∧
    ChanceNeedsST MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x) ∧
    ZeroArbitraryBoundary MGd .w0 ∧
    PracticalKnowledge2 MGd .w0 (KTruth MGd) (fun X => X .u) ∧
    PrivativeTheory (GoodTop MGd) (BadNone MGd) ∧
    EndsPositive MGd .w0 (GoodTop MGd) (WillsNone MGd) ∧
    ¬ ∃ z, Profile311 MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x) (fun X => X .u) (KTruth MGd) (BadNone MGd) (WillsNone MGd) z :=
  ⟨fg_mut_GDG.1,
   fg_mut_GDG.2.1,
   fg_mut_GDG.2.2.1,
   fg_mut_GDG.2.2.2.1,
   fg_mut_GDG.2.2.2.2.2.2.2.1,
   fg_mut_GDG.2.2.2.2.2.2.2.2.1,
   mgd_zab,
   pk2_truth MGd .w0 _,
   priv_trivial MGd,
   ends_none MGd .w0 _,
   no_profile311_of_no_fg MGd .w0 ST_c (fun X => ∃ x, X x ∧ ST_c .w0 x) (fun X => X .u) _ _ _ fg_mut_GDG.2.2.2.2.2.2.2.2.2⟩

theorem s311_mut_Dic :
    M3.AxA3 ∧
    M3.AxA2 .w0 ∧
    STPrem M3 .w0 ST_a .a ∧
    GDG M3 .w0 ∧
    ¬ Dichotomy M3 .w0 (fun _ => False) (fun _ => False) ∧
    ChanceNeedsST M3 .w0 ST_a (fun _ => False) ∧
    ZeroArbitraryBoundary M3 .w0 ∧
    PracticalKnowledge2 M3 .w0 (KTruth M3) (fun _ => False) ∧
    PrivativeTheory (GoodTop M3) (BadNone M3) ∧
    EndsPositive M3 .w0 (GoodTop M3) (WillsNone M3) ∧
    ¬ ∃ z, Profile311 M3 .w0 ST_a (fun _ => False) (fun _ => False) (KTruth M3) (BadNone M3) (WillsNone M3) z :=
  ⟨fg_mut_Dichotomy.1,
   fg_mut_Dichotomy.2.1,
   fg_mut_Dichotomy.2.2.1,
   fg_mut_Dichotomy.2.2.2.1,
   fg_mut_Dichotomy.2.2.2.2.2.2.2.1,
   fg_mut_Dichotomy.2.2.2.2.2.2.2.2.1,
   m3_zab,
   pk2_truth M3 .w0 _,
   priv_trivial M3,
   ends_none M3 .w0 _,
   no_profile311_of_no_fg M3 .w0 ST_a (fun _ => False) (fun _ => False) _ _ _ fg_mut_Dichotomy.2.2.2.2.2.2.2.2.2⟩

theorem s311_mut_Ch :
    M3.AxA3 ∧
    M3.AxA2 .w0 ∧
    STPrem M3 .w0 ST_a .a ∧
    GDG M3 .w0 ∧
    Dichotomy M3 .w0 (fun _ => True) (fun _ => False) ∧
    ¬ ChanceNeedsST M3 .w0 ST_a (fun _ => True) ∧
    ZeroArbitraryBoundary M3 .w0 ∧
    PracticalKnowledge2 M3 .w0 (KTruth M3) (fun _ => False) ∧
    PrivativeTheory (GoodTop M3) (BadNone M3) ∧
    EndsPositive M3 .w0 (GoodTop M3) (WillsNone M3) ∧
    ¬ ∃ z, Profile311 M3 .w0 ST_a (fun _ => True) (fun _ => False) (KTruth M3) (BadNone M3) (WillsNone M3) z :=
  ⟨fg_mut_ChanceST.1,
   fg_mut_ChanceST.2.1,
   fg_mut_ChanceST.2.2.1,
   fg_mut_ChanceST.2.2.2.1,
   fg_mut_ChanceST.2.2.2.2.2.2.2.1,
   fg_mut_ChanceST.2.2.2.2.2.2.2.2.1,
   m3_zab,
   pk2_truth M3 .w0 _,
   priv_trivial M3,
   ends_none M3 .w0 _,
   no_profile311_of_no_fg M3 .w0 ST_a (fun _ => True) (fun _ => False) _ _ _ fg_mut_ChanceST.2.2.2.2.2.2.2.2.2⟩

theorem s311_mut_ZAB :
    MMcEar.AxA3 ∧
    MMcEar.AxA2 .w0 ∧
    STPrem MMcEar .w0 ST_a .a ∧
    GDG MMcEar .w0 ∧
    Dichotomy MMcEar .w0 ChM3 AgM3 ∧
    ChanceNeedsST MMcEar .w0 ST_a ChM3 ∧
    ¬ ZeroArbitraryBoundary MMcEar .w0 ∧
    PracticalKnowledge2 MMcEar .w0 (KTruth MMcEar) AgM3 ∧
    PrivativeTheory (GoodTop MMcEar) (BadNone MMcEar) ∧
    EndsPositive MMcEar .w0 (GoodTop MMcEar) (WillsNone MMcEar) ∧
    ¬ ∃ z, Profile311 MMcEar .w0 ST_a ChM3 AgM3 (KTruth MMcEar) (BadNone MMcEar) (WillsNone MMcEar) z :=
  ⟨mcear_primitives.p1,
   mcear_primitives.p2,
   mcear_primitives.p3,
   mcear_primitives.p4,
   mcear_primitives.p8,
   mcear_primitives.p9,
   mcear_not_zab,
   pk2_truth MMcEar .w0 _,
   priv_trivial MMcEar,
   ends_none MMcEar .w0 _,
   fun ⟨z, hz⟩ => mcear_countermodel.2.2 ⟨z, hz.1, hz.2.1⟩⟩

theorem s311_mut_PK2 :
    M3.AxA3 ∧
    M3.AxA2 .w0 ∧
    STPrem M3 .w0 ST_a .a ∧
    GDG M3 .w0 ∧
    Dichotomy M3 .w0 ChM3 AgM3 ∧
    ChanceNeedsST M3 .w0 ST_a ChM3 ∧
    ZeroArbitraryBoundary M3 .w0 ∧
    ¬ PracticalKnowledge2 M3 .w0 (fun _ _ _ => False) AgM3 ∧
    PrivativeTheory (GoodTop M3) (BadNone M3) ∧
    EndsPositive M3 .w0 (GoodTop M3) (WillsNone M3) ∧
    ¬ ∃ z, Profile311 M3 .w0 ST_a ChM3 AgM3 (fun _ _ _ => False) (BadNone M3) (WillsNone M3) z :=
  ⟨m3_core.A3,
   m3_core.A2,
   m3_stprem_a,
   m3_gdg,
   m3_dichotomy,
   fun _ h => h,
   m3_zab,
   selection_not_knowledge.2,
   priv_trivial M3,
   ends_none M3 .w0 _,
   fun ⟨_, hz⟩ => hz.2.2.1 _ settled_a⟩

theorem s311_mut_Priv :
    M3.AxA3 ∧
    M3.AxA2 .w0 ∧
    STPrem M3 .w0 ST_a .a ∧
    GDG M3 .w0 ∧
    Dichotomy M3 .w0 ChM3 AgM3 ∧
    ChanceNeedsST M3 .w0 ST_a ChM3 ∧
    ZeroArbitraryBoundary M3 .w0 ∧
    PracticalKnowledge2 M3 .w0 (KTruth M3) AgM3 ∧
    ¬ PrivativeTheory GoodM BadM ∧
    EndsPositive M3 .w0 GoodM WillsTop ∧
    ¬ ∃ z, Profile311 M3 .w0 ST_a ChM3 AgM3 (KTruth M3) BadM WillsTop z :=
  ⟨m3_core.A3,
   m3_core.A2,
   m3_stprem_a,
   m3_gdg,
   m3_dichotomy,
   fun _ h => h,
   m3_zab,
   pk2_truth M3 .w0 _,
   law_symmetry_broken BadM GoodM mirror_theory,
   endsM_top,
   fun ⟨_, hz⟩ => hz.2.2.2 (fun _ => True) (fun _ => trivial) (Or.inl fun _ => trivial)⟩

theorem s311_mut_Ends :
    M3.AxA3 ∧
    M3.AxA2 .w0 ∧
    STPrem M3 .w0 ST_a .a ∧
    GDG M3 .w0 ∧
    Dichotomy M3 .w0 ChM3 AgM3 ∧
    ChanceNeedsST M3 .w0 ST_a ChM3 ∧
    ZeroArbitraryBoundary M3 .w0 ∧
    PracticalKnowledge2 M3 .w0 (KTruth M3) AgM3 ∧
    PrivativeTheory GoodP BadP ∧
    ¬ EndsPositive M3 .w0 GoodP WillsBadP ∧
    ¬ ∃ z, Profile311 M3 .w0 ST_a ChM3 AgM3 (KTruth M3) BadP WillsBadP z :=
  ⟨m3_core.A3,
   m3_core.A2,
   m3_stprem_a,
   m3_gdg,
   m3_dichotomy,
   fun _ h => h,
   m3_zab,
   pk2_truth M3 .w0 _,
   privative_P,
   fun h => match h .u (fun w => w = .w1) (fun _ => Iff.rfl) with
      | Or.inl hn => hn (privative_P.priv _ (fun _ => Iff.rfl))
      | Or.inr hl => m3_not_lacks_u hl,
   fun ⟨_, hz⟩ => hz.2.2.2 (fun w => w = .w1) (fun _ => Iff.rfl) (fun _ => Iff.rfl)⟩

-- TABLA v3.11: 10 filas; en cada una falla UNA premisa, valen las otras 9 y
-- no existe el perfil.
theorem supreme311_mutant_table :
    type_of% s311_mut_A3 ∧
    type_of% s311_mut_A2 ∧
    type_of% s311_mut_ST ∧
    type_of% s311_mut_GDG ∧
    type_of% s311_mut_Dic ∧
    type_of% s311_mut_Ch ∧
    type_of% s311_mut_ZAB ∧
    type_of% s311_mut_PK2 ∧
    type_of% s311_mut_Priv ∧
    type_of% s311_mut_Ends :=
  ⟨s311_mut_A3, s311_mut_A2, s311_mut_ST, s311_mut_GDG, s311_mut_Dic, s311_mut_Ch, s311_mut_ZAB, s311_mut_PK2, s311_mut_Priv, s311_mut_Ends⟩

-- ============================================================
-- 96. TABLA `#print axioms` v3.11 (Lean 4.36.0, teoremas de §89–§95)
-- ============================================================
--   carroll_gdg                              CONSTRUCTIVO (0 axiomas)
--   carroll_nc                               SIN ELECCIÓN (propext)
--   carroll_local_consistent                 SIN ELECCIÓN (propext)
--   sci_brute_price                          CONSTRUCTIVO (0 axiomas)
--   sci_finite_forces_ground                 CONSTRUCTIVO (0 axiomas)
--   sci_dilemma                              CLÁSICO (propext, Classical.choice, Quot.sound)
--   lawlike_count                            SIN ELECCIÓN (propext, Quot.sound)
--   lawlike_fraction                         SIN ELECCIÓN (propext, Quot.sound)
--   mul4_comm                                SIN ELECCIÓN (propext)
--   equal_footing                            SIN ELECCIÓN (propext)
--   selector_breaks_tie                      SIN ELECCIÓN (propext)
--   zab_clarke                               CONSTRUCTIVO (0 axiomas)
--   zab_uniqueNec                            CONSTRUCTIVO (0 axiomas)
--   zab_noBrute                              CONSTRUCTIVO (0 axiomas)
--   zab_distDown_at                          SIN ELECCIÓN (propext, Quot.sound)
--   ase_exists                               CONSTRUCTIVO (0 axiomas)
--   zab_plenitude                            CLÁSICO (propext, Classical.choice, Quot.sound)
--   mzab_u_everywhere                        SIN ELECCIÓN (propext)
--   mzab_not_cont_u                          SIN ELECCIÓN (propext)
--   mzab_nec_only_u                          SIN ELECCIÓN (propext)
--   mzab_separation                          SIN ELECCIÓN (propext)
--   m3_ase_only_u                            CONSTRUCTIVO (0 axiomas)
--   m3_zab                                   CONSTRUCTIVO (0 axiomas)
--   zab_not_P11                              SIN ELECCIÓN (propext)
--   mcear_not_zab                            CONSTRUCTIVO (0 axiomas)
--   old_canBring_trivial                     CONSTRUCTIVO (0 axiomas)
--   old_pk_gives_necessary                   CONSTRUCTIVO (0 axiomas)
--   bringsAbout_true                         CONSTRUCTIVO (0 axiomas)
--   bringsAbout_not_necessary                CONSTRUCTIVO (0 axiomas)
--   brings_of_sole                           CONSTRUCTIVO (0 axiomas)
--   omniscientC_of_pk2                       CONSTRUCTIVO (0 axiomas)
--   pk2_cost                                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   selection_basis_of_power                 CONSTRUCTIVO (0 axiomas)
--   selection_not_knowledge                  CONSTRUCTIVO (0 axiomas)
--   law_symmetry_broken                      CONSTRUCTIVO (0 axiomas)
--   not_lacks_of_fg                          CONSTRUCTIVO (0 axiomas)
--   good_of_privative                        CONSTRUCTIVO (0 axiomas)
--   maximally_evil_contradicts_aseity        CONSTRUCTIVO (0 axiomas)
--   badM_w0                                  CONSTRUCTIVO (0 axiomas)
--   mirror_theory                            CONSTRUCTIVO (0 axiomas)
--   m3_not_lacks_u                           CONSTRUCTIVO (0 axiomas)
--   law_mirror_consistent                    CONSTRUCTIVO (0 axiomas)
--   ends_cost                                CLÁSICO (propext, Classical.choice, Quot.sound)
--   primitivesC_of_311                       SIN ELECCIÓN (propext, Quot.sound)
--   supreme311_theorem                       SIN ELECCIÓN (propext, Quot.sound)
--   zab_cost                                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   encierro_v311                            CLÁSICO (propext, Classical.choice, Quot.sound)
--   goodP_w0                                 CONSTRUCTIVO (0 axiomas)
--   privative_P                              SIN ELECCIÓN (propext)
--   endsP_top                                CONSTRUCTIVO (0 axiomas)
--   m3_pk2_truth                             CONSTRUCTIVO (0 axiomas)
--   supreme311_consistent                    SIN ELECCIÓN (propext, Quot.sound)
--   priv_trivial                             CONSTRUCTIVO (0 axiomas)
--   ends_none                                CONSTRUCTIVO (0 axiomas)
--   pk2_truth                                CONSTRUCTIVO (0 axiomas)
--   no_profile311_of_no_fg                   CONSTRUCTIVO (0 axiomas)
--   ma3_zab                                  CONSTRUCTIVO (0 axiomas)
--   mgd_zab                                  CONSTRUCTIVO (0 axiomas)
--   carroll_dic                              CONSTRUCTIVO (0 axiomas)
--   carroll_zab                              CONSTRUCTIVO (0 axiomas)
--   endsM_top                                CONSTRUCTIVO (0 axiomas)
--   settled_a                                CONSTRUCTIVO (0 axiomas)
--   s311_mut_A3                              CONSTRUCTIVO (0 axiomas)
--   s311_mut_A2                              SIN ELECCIÓN (propext)
--   s311_mut_ST                              CONSTRUCTIVO (0 axiomas)
--   s311_mut_GDG                             CONSTRUCTIVO (0 axiomas)
--   s311_mut_Dic                             CLÁSICO (propext, Classical.choice, Quot.sound)
--   s311_mut_Ch                              CONSTRUCTIVO (0 axiomas)
--   s311_mut_ZAB                             CLÁSICO (propext, Classical.choice, Quot.sound)
--   s311_mut_PK2                             CONSTRUCTIVO (0 axiomas)
--   s311_mut_Priv                            CONSTRUCTIVO (0 axiomas)
--   s311_mut_Ends                            SIN ELECCIÓN (propext)
--   supreme311_mutant_table                  CLÁSICO (propext, Classical.choice, Quot.sound)
-- Ningún axioma propio; ningún sorry.

-- ############################################################
-- v3.12 — FICHA DE ABISMOS (Ivan t3409u/t3410u): cada salida restante
-- tiene un precio formal; la salida sigue siendo LÓGICAMENTE posible.
-- ############################################################

-- ============================================================
-- 97. ABISMO 1 (hecho bruto, Carroll): colapso escéptico por PARIDAD
-- ============================================================
-- Postura epistémica del agente: `Req Y` = sus principios EXIGEN que la
-- pluralidad Y tenga fundamento. Creencias = contingentes; `Evid` = evidencia.
-- Garantía (internalista, NEGABLE): una creencia está garantizada si los
-- principios del agente exigen su fundamento y éste es evidencial.
def Warranted (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) (Evid : M.D → Prop)
    (b : M.D) : Prop :=
  Req (fun y => y = b) ∧ ∃ X, M.G w0 X (fun y => y = b) ∧ ∀ x, X x → Evid x

-- Premisa de PARIDAD ("BrutenessLicense", NEGABLE): los principios no distinguen
-- entre pluralidades contingentes no vacías (si se licencia un contingente sin
-- fundamento, nada restringe cuál).
def BrutenessParity (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) : Prop :=
  ∀ Y Y' : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) →
    (∃ y, Y' y) → (∀ y, Y' y → M.Cont w0 y) → (Req Y ↔ Req Y')

-- Veracidad: lo que los principios exigen, se cumple.
def Veridical (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) : Prop :=
  ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → Req Y → ∃ X, M.G w0 X Y

-- Colapso de la exigencia explicativa (0 axiomas): con ¬A2, paridad y veracidad,
-- los principios NO exigen fundamento para NINGÚN contingente. Inducción (la
-- próxima instancia), causalidad (el efecto) e inferencia (la conclusión como
-- creencia) son instancias de esta misma fórmula, no teoremas distintos.
theorem explanatory_demand_collapse (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop)
    (hPar : BrutenessParity M w0 Req) (hVer : Veridical M w0 Req) (hNo : ¬ M.AxA2 w0) :
    ∀ y, M.Cont w0 y → ¬ Req (fun z => z = y) := by
  intro y hy hR
  apply hNo
  intro Y hNE hAll
  exact hVer Y hNE hAll ((hPar (fun z => z = y) Y ⟨y, rfl⟩ (fun z e => by rw [e]; exact hy) hNE hAll).mp hR)

-- COLAPSO ESCÉPTICO (0 axiomas): ninguna creencia contingente está garantizada,
-- incluidas "ateísmo" y "ciencia".
theorem brute_fact_skeptical_collapse (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop)
    (Evid : M.D → Prop) (hPar : BrutenessParity M w0 Req) (hVer : Veridical M w0 Req)
    (hNo : ¬ M.AxA2 w0) : ∀ b, M.Cont w0 b → ¬ Warranted M w0 Req Evid b :=
  fun b hb hW => explanatory_demand_collapse M w0 Req hPar hVer hNo b hb hW.1

-- AUTO-SOCAVAMIENTO (0 axiomas): afirmar ¬A2 con garantía (creencia contingente)
-- bajo paridad y veracidad es contradictorio.
theorem carroll_self_undermining (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop)
    (Evid : M.D → Prop) (bNotA2 : M.D) (hPar : BrutenessParity M w0 Req)
    (hVer : Veridical M w0 Req) (hb : M.Cont w0 bNotA2) (hW : Warranted M w0 Req Evid bNotA2)
    (hNo : ¬ M.AxA2 w0) : False :=
  brute_fact_skeptical_collapse M w0 Req Evid hPar hVer hNo bNotA2 hb hW

-- Precio de negar la paridad: una frontera explícita entre pluralidades
-- exigidas y no exigidas (análoga a lo que ZAB prohíbe para lo a se).
def CostParity (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) : Prop :=
  ∃ Y Y' : M.D → Prop, (∃ y, Y y) ∧ (∀ y, Y y → M.Cont w0 y) ∧
    (∃ y, Y' y) ∧ (∀ y, Y' y → M.Cont w0 y) ∧ Req Y ∧ ¬ Req Y'

-- ---------- Salida honesta: paridad RESTRINGIDA (lo finito sí, la totalidad no) ----------
def ReqFin : (Nat → Prop) → Prop := fun Y => (∃ y, Y y) ∧ ∃ l : List Nat, ∀ y, Y y ↔ y ∈ l

theorem carroll_all_cont (y : Nat) : M_Carroll_Local.Cont .w0 y := ⟨trivial, .w1, trivial, fun h => h⟩

theorem carroll_restricted_escape :
    Veridical M_Carroll_Local .w0 ReqFin ∧ ¬ M_Carroll_Local.AxA2 .w0 ∧
    (∀ b, Warranted M_Carroll_Local .w0 ReqFin (fun _ => True) b) ∧
    ¬ BrutenessParity M_Carroll_Local .w0 ReqFin ∧ CostParity M_Carroll_Local .w0 ReqFin := by
  have hCost : CostParity M_Carroll_Local .w0 ReqFin := by
    refine ⟨fun y => y = (0 : Nat), M_Carroll_Local.Cont .w0, ⟨_, rfl⟩,
      fun y _ => carroll_all_cont y, ⟨_, carroll_all_cont 0⟩, fun _ h => h,
      ⟨⟨_, rfl⟩, [0], fun y => ⟨fun e => by rw [e]; exact List.mem_singleton.mpr rfl,
        fun h => List.mem_singleton.mp h⟩⟩, ?_⟩
    intro h
    cases h.2 with
    | intro l hl =>
      exact Nat.not_succ_le_self _ (mem_le_listSum l _ ((hl _).mp (carroll_all_cont _)))
  refine ⟨?_, fin_psr_not_enough.2.2.2.2, fun b => ?_, fun hP => ?_, hCost⟩
  · intro Y hNE hAll hR
    cases hR.2 with
    | intro l hl =>
      cases fin_psr_not_enough.1 l (match hNE with | ⟨y, hy⟩ => ⟨y, (hl y).mp hy⟩)
          (fun y _ => carroll_all_cont y) with
      | intro X hX =>
        have e : (fun y => y ∈ l) = Y := funext fun y => propext (hl y).symm
        exact ⟨X, e ▸ hX⟩
  · refine ⟨⟨⟨b, rfl⟩, [b], fun y => ⟨fun e => by rw [e]; exact List.mem_singleton.mpr rfl,
      fun h => List.mem_singleton.mp h⟩⟩, ?_⟩
    cases finhume_keeps_finite_agg.1 b (carroll_all_cont b) with
    | intro X hX => exact ⟨X, hX, fun _ _ => trivial⟩
  · cases hCost with
    | intro Y h => cases h with
      | intro Y' h =>
        exact h.2.2.2.2.2 ((hP Y Y' h.1 h.2.1 h.2.2.1 h.2.2.2.1).mp h.2.2.2.2.1)

-- ---------- Sin veracidad no hay colapso (mutante de `Veridical`) ----------
theorem veridical_needed :
    BrutenessParity M_Carroll_Local .w0 (fun _ => True) ∧ ¬ Veridical M_Carroll_Local .w0 (fun _ => True) ∧
    ¬ M_Carroll_Local.AxA2 .w0 ∧ (∀ b, Warranted M_Carroll_Local .w0 (fun _ => True) (fun _ => True) b) :=
  ⟨fun _ _ _ _ _ _ => Iff.rfl,
   fun h => fin_psr_not_enough.2.2.2.2 fun Y hNE hAll => h Y hNE hAll trivial,
   fin_psr_not_enough.2.2.2.2,
   fun b => ⟨trivial, match finhume_keeps_finite_agg.1 b (carroll_all_cont b) with
     | ⟨X, hX⟩ => ⟨X, hX, fun _ _ => trivial⟩⟩⟩

-- ---------- Sin garantía internalista no hay colapso (externismo) ----------
def WarrantedExt (M : Model) (w0 : M.W) (Evid : M.D → Prop) (b : M.D) : Prop :=
  ∃ X, M.G w0 X (fun y => y = b) ∧ ∀ x, X x → Evid x

theorem externalist_escape :
    BrutenessParity M_Carroll_Local .w0 (fun _ => False) ∧
    Veridical M_Carroll_Local .w0 (fun _ => False) ∧ ¬ M_Carroll_Local.AxA2 .w0 ∧
    ∀ b, WarrantedExt M_Carroll_Local .w0 (fun _ => True) b :=
  ⟨fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ h => h.elim, fin_psr_not_enough.2.2.2.2,
   fun b => match finhume_keeps_finite_agg.1 b (carroll_all_cont b) with
     | ⟨X, hX⟩ => ⟨X, hX, fun _ _ => trivial⟩⟩

-- ============================================================
-- 98. ABISMO 2 (Oppy): el necesario concede el fundamento
-- ============================================================
-- (a) Un necesario FÍSICO contradice la contingencia de lo físico (STPrem). 0 ax.
theorem oppy_physical_necessary_impossible (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (st : M.D) (hST : STPrem M w0 ST st) (o : M.D) (hN : M.NecEx w0 o) (hP : ST w0 o) : False :=
  necEx_not_cont M w0 o hN (st_implies_cont_derived M w0 ST st hST.1 hST.2 o hP)

-- (b) Sin Dicotomía (negando sólo agencia), las demás premisas dan un fundamento
-- único con TODO el perfil de los pisos 0–1 salvo la agencia: necesario,
-- necesariamente necesario, ilimitado, incausado, no espaciotemporal, fundamento
-- único de lo contingente, poder indeterminista no azaroso. Clásico sólo por P6.
theorem oppy_concedes_ground (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (h3 : M.AxA3) (h2 : M.AxA2 w0) (hST : STPrem M w0 ST st)
    (hG : GDG M w0) (hCh : ChanceNeedsST M w0 ST Chancy) (hZ : ZeroArbitraryBoundary M w0) :
    ∃ u, FirstGround M w0 ST Chancy (fun _ => True) u ∧
      ∀ v, FirstGround M w0 ST Chancy (fun _ => True) v → v = u := by
  have ax : M.CoreAxioms w0 := ⟨⟨st, hST.2⟩, h2, h3⟩
  cases ase_exists M w0 ax with
  | intro x hx =>
    exact first_ground_theorem_dn M w0 ST st Chancy (fun _ => True)
      ⟨h3, h2, hST, hG, zab_uniqueNec M w0 hZ ⟨st, hST.2⟩, zab_distDown_at M w0 hZ x hx 0 w0 rfl,
       zab_clarke M w0 hZ, fun _ _ => Or.inr trivial, hCh⟩

-- (c) Si el necesario no fija NADA contingente, entonces ¬A2: se cae al abismo 1.
theorem oppy_no_fix_falls (M : Model) (w0 : M.W) (h1 : M.AxA1 w0) (h3 : M.AxA3)
    (hNoFix : ∀ x, M.NecExConstructive w0 x → ∀ X Y, M.G w0 X Y → (∃ y, Y y) →
      (∀ y, Y y → M.Cont w0 y) → ¬ X x) : ¬ M.AxA2 w0 := by
  intro h2
  cases Model.theorem1a_constructive_ground M w0 ⟨h1, h2, h3⟩ with
  | intro X h =>
    cases h.2.1 with
    | intro u hu => exact hNoFix u (h.2.2.1 u hu) X _ h.1 h1 (fun _ h => h) hu

-- ============================================================
-- 99. ABISMO 3 (negar A3 por autofundamentación): colapso explicativo
-- ============================================================
def SelfGrounds (M : Model) (w0 : M.W) (Y : M.D → Prop) : Prop := M.G w0 Y Y

-- Paridad de autofundamentación (NEGABLE): si una pluralidad contingente se
-- autofundamenta, nada distingue a las demás.
def SelfGroundParity (M : Model) (w0 : M.W) : Prop :=
  (∃ Y : M.D → Prop, (∃ y, Y y) ∧ (∀ y, Y y → M.Cont w0 y) ∧ SelfGrounds M w0 Y) →
    ∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → SelfGrounds M w0 Y

-- Irreflexividad (usada en la explicación científica): nada se explica a sí mismo.
def Irreflexive (M : Model) (w0 : M.W) : Prop :=
  ∀ X Y, M.G w0 X Y → ¬ ∃ z, X z ∧ Y z

-- COLAPSO EXPLICATIVO (0 axiomas): toda pluralidad contingente queda "explicada"
-- por sí misma (A2 se vuelve trivial), se pierde la irreflexividad y A3.
theorem self_ground_collapse (M : Model) (w0 : M.W) (hPar : SelfGroundParity M w0)
    (hS : ∃ Y : M.D → Prop, (∃ y, Y y) ∧ (∀ y, Y y → M.Cont w0 y) ∧ SelfGrounds M w0 Y) :
    (∀ Y : M.D → Prop, (∃ y, Y y) → (∀ y, Y y → M.Cont w0 y) → M.G w0 Y Y) ∧
    M.AxA2 w0 ∧ ¬ Irreflexive M w0 ∧ ¬ M.AxA3 := by
  have hAll := hPar hS
  refine ⟨hAll, fun Y hNE hC => ⟨Y, hAll Y hNE hC⟩, fun hI => ?_, fun h3 => ?_⟩
  · cases hS with
    | intro Y hY =>
      cases hY.1 with
      | intro y hy => exact hI Y Y hY.2.2 ⟨y, hy, hy⟩
  · cases hS with
    | intro Y hY =>
      cases hY.1 with
      | intro y hy => exact (h3 w0 Y Y hY.2.2).2.2.2 y hy hy

-- Salida honesta: sólo la TOTALIDAD {a,b} se autofundamenta (paridad negada).
def MSelfTot : Model where
  W := W3
  R := fun _ _ => True
  D := D3
  E := E3
  G := fun _ X Y => (∀ z, Y z ↔ (z = .a ∨ z = .b)) ∧ ∀ z, X z ↔ Y z

theorem selftot_escape :
    (∃ Y : D3 → Prop, (∃ y, Y y) ∧ (∀ y, Y y → MSelfTot.Cont .w0 y) ∧ SelfGrounds MSelfTot .w0 Y) ∧
    ¬ SelfGroundParity MSelfTot .w0 := by
  have hS : ∃ Y : D3 → Prop, (∃ y, Y y) ∧ (∀ y, Y y → MSelfTot.Cont .w0 y) ∧
      SelfGrounds MSelfTot .w0 Y := by
    refine ⟨fun z => z = .a ∨ z = .b, ⟨.a, Or.inl rfl⟩, fun y hy => ?_,
      fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    cases hy with
    | inl e => rw [e]; exact ⟨trivial, .w2, trivial, fun h => h⟩
    | inr e => rw [e]; exact ⟨trivial, .w1, trivial, fun h => h⟩
  refine ⟨hS, fun hP => ?_⟩
  have h := (hP hS (fun z => z = .a) ⟨.a, rfl⟩
    (fun y hy => by rw [hy]; exact ⟨trivial, .w2, trivial, fun h => h⟩)).1 .b
  have e : D3.b = D3.a := h.mpr (Or.inr rfl)
  cases e

-- ============================================================
-- 100. ABISMO 4 (negar la teoría privativa): el argumento del mal pierde su
--      capacidad de DISCRIMINAR entre el hacedor bueno y el malvado
-- ============================================================
-- Un hacedor que excluye todo lo V del mundo actual.
def MakerExcludes {W : Type} (V : (W → Prop) → Prop) (w0 : W) : Prop := ∀ p, V p → ¬ p w0

-- El argumento del mal DISCRIMINA si el mundo refuta al hacedor bueno (que
-- excluiría los males) pero NO al malvado (que excluiría los bienes).
def EvilArgDiscriminates {W : Type} (Good Bad : (W → Prop) → Prop) (w0 : W) : Prop :=
  ¬ MakerExcludes Bad w0 ∧ MakerExcludes Good w0

-- Bajo la teoría privativa la mera existencia refuta al hacedor malvado (0 ax.).
theorem privative_refutes_evil_maker {W : Type} (Good Bad : (W → Prop) → Prop) (w0 : W)
    (h : PrivativeTheory Good Bad) : ¬ MakerExcludes Good w0 :=
  fun hE => hE _ h.top trivial

-- Bajo la teoría espejo, la mera existencia refuta al hacedor bueno (0 ax.).
theorem mirror_refutes_good_maker {W : Type} (Good Bad : (W → Prop) → Prop) (w0 : W)
    (h : PrivativeTheory Bad Good) : ¬ MakerExcludes Bad w0 :=
  fun hE => hE _ h.top trivial

-- PRECIO (0 axiomas): para que el argumento del mal discrimine hay que negar la
-- teoría privativa Y sostener que NINGÚN bien es actual en el mundo.
theorem evil_argument_needs_asymmetry {W : Type} (Good Bad : (W → Prop) → Prop) (w0 : W)
    (h : EvilArgDiscriminates Good Bad w0) :
    ¬ PrivativeTheory Good Bad ∧ ∀ g, Good g → ¬ g w0 :=
  ⟨fun hP => privative_refutes_evil_maker Good Bad w0 hP h.2, h.2⟩

-- Con valores no triviales (M3, teoría privativa) el argumento NO discrimina.
theorem evil_arg_not_discriminating : ¬ EvilArgDiscriminates GoodP BadP .w0 :=
  fun h => (evil_argument_needs_asymmetry GoodP BadP .w0 h).1 privative_P

-- Corolario explícito (0 axiomas): las creencias "ateísmo" y "ciencia", si son
-- contingentes, quedan ambas sin garantía en el abismo 1.
theorem atheism_and_science_unwarranted (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop)
    (Evid : M.D → Prop) (bAth bSci : M.D) (hA : M.Cont w0 bAth) (hS : M.Cont w0 bSci)
    (hPar : BrutenessParity M w0 Req) (hVer : Veridical M w0 Req) (hNo : ¬ M.AxA2 w0) :
    ¬ Warranted M w0 Req Evid bAth ∧ ¬ Warranted M w0 Req Evid bSci :=
  ⟨brute_fact_skeptical_collapse M w0 Req Evid hPar hVer hNo bAth hA,
   brute_fact_skeptical_collapse M w0 Req Evid hPar hVer hNo bSci hS⟩

-- ============================================================
-- 101. TEOREMA DEL ABISMO: o el perfil existe, o se cae en un abismo con nombre
-- ============================================================
-- Bajo las dos premisas epistémicas (paridad y veracidad, AMBAS negables), cada
-- salida se identifica con su caída. Clásico (análisis de casos sobre premisas).
theorem abyss_theorem (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (Req : (M.D → Prop) → Prop) (Evid : M.D → Prop)
    (hPar : BrutenessParity M w0 Req) (hVer : Veridical M w0 Req) :
    (∃ u, Profile311 M w0 ST Chancy Agential K Bad Wills u ∧
        ∀ v, Profile311 M w0 ST Chancy Agential K Bad Wills v → v = u) ∨
    (¬ M.AxA2 w0 ∧ ∀ b, M.Cont w0 b → ¬ Warranted M w0 Req Evid b) ∨
    ¬ M.AxA3 ∨
    ¬ STPrem M w0 ST st ∨
    ¬ GDG M w0 ∨
    ¬ ChanceNeedsST M w0 ST Chancy ∨
    ¬ ZeroArbitraryBoundary M w0 ∨
    (¬ Dichotomy M w0 Chancy Agential ∧
        ∃ u, FirstGround M w0 ST Chancy (fun _ => True) u ∧
          ∀ v, FirstGround M w0 ST Chancy (fun _ => True) v → v = u) ∨
    ¬ PracticalKnowledge2 M w0 K Agential ∨
    (¬ PrivativeTheory Good Bad ∧
        (EvilArgDiscriminates Good Bad w0 → ∀ g, Good g → ¬ g w0)) ∨
    ¬ EndsPositive M w0 Good Wills := by
  cases Classical.em (M.AxA2 w0) with
  | inr h2 => exact Or.inr (Or.inl ⟨h2, brute_fact_skeptical_collapse M w0 Req Evid hPar hVer h2⟩)
  | inl h2 =>
  cases Classical.em M.AxA3 with
  | inr h => exact Or.inr (Or.inr (Or.inl h))
  | inl h3 =>
  cases Classical.em (STPrem M w0 ST st) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | inl hST =>
  cases Classical.em (GDG M w0) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  | inl hG =>
  cases Classical.em (ChanceNeedsST M w0 ST Chancy) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  | inl hCh =>
  cases Classical.em (ZeroArbitraryBoundary M w0) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  | inl hZ =>
  cases Classical.em (Dichotomy M w0 Chancy Agential) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h, oppy_concedes_ground M w0 ST st Chancy h3 h2 hST hG hCh hZ⟩)))))))
  | inl hD =>
  cases Classical.em (PracticalKnowledge2 M w0 K Agential) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h))))))))
  | inl hK =>
  cases Classical.em (PrivativeTheory Good Bad) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨h, fun hD => (evil_argument_needs_asymmetry Good Bad w0 hD).2⟩)))))))))
  | inl hP =>
  cases Classical.em (EndsPositive M w0 Good Wills) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr h)))))))))
  | inl hE =>
  exact Or.inl (supreme311_theorem M w0 ST st Chancy Agential K Good Bad Wills
    ⟨h3, h2, hST, hG, hD, hCh, hZ, hK, hP, hE⟩)

-- FICHA DE ABISMOS: por cada salida, la caída probada y la salida honesta con su
-- precio. (Conjunción de los enunciados de los teoremas citados.)
theorem abyss_sheet :
    -- Salida 1 (hecho bruto): colapso escéptico / auto-socavamiento ...
    type_of% brute_fact_skeptical_collapse ∧
    type_of% atheism_and_science_unwarranted ∧
    type_of% carroll_self_undermining ∧
    -- ... salvo negando paridad (frontera explícita), veracidad o internismo.
    type_of% carroll_restricted_escape ∧
    type_of% veridical_needed ∧
    type_of% externalist_escape ∧
    -- Salida 2 (Oppy): necesario físico imposible; necesario no físico = fundamento;
    -- necesario que no fija nada = vuelta al abismo 1.
    type_of% oppy_physical_necessary_impossible ∧
    type_of% oppy_concedes_ground ∧
    type_of% oppy_no_fix_falls ∧
    -- Salida 3 (autofundamentación): colapso explicativo, salvo frontera explícita.
    type_of% self_ground_collapse ∧
    type_of% selftot_escape ∧
    -- Salida 4 (negar privatio): el argumento del mal deja de discriminar.
    type_of% @evil_argument_needs_asymmetry ∧
    type_of% evil_arg_not_discriminating ∧
    type_of% law_mirror_consistent :=
  ⟨brute_fact_skeptical_collapse, atheism_and_science_unwarranted, carroll_self_undermining,
   carroll_restricted_escape, veridical_needed, externalist_escape,
   oppy_physical_necessary_impossible, oppy_concedes_ground, oppy_no_fix_falls,
   self_ground_collapse, selftot_escape, evil_argument_needs_asymmetry,
   evil_arg_not_discriminating, law_mirror_consistent⟩

-- ============================================================
-- 102. CONSISTENCIA del conjunto y MUTANTES de las premisas nuevas
-- ============================================================
theorem m3_all_warranted (c : D3) (hc : M3.Cont .w0 c) :
    Warranted M3 .w0 (fun _ => True) (fun _ => True) c := by
  refine ⟨trivial, ?_⟩
  cases m3_core.A2 (fun y => y = c) ⟨c, rfl⟩ (fun y e => by rw [e]; exact hc) with
  | intro X hX => exact ⟨X, hX, fun _ _ => trivial⟩

-- Todas las premisas v3.11 + paridad + veracidad + garantía de toda creencia
-- contingente son satisfacibles juntas (M3, valores no triviales).
theorem abyss_consistent :
    Premises311 M3 .w0 ST_a .a ChM3 AgM3 (KTruth M3) GoodP BadP WillsTop ∧
    BrutenessParity M3 .w0 (fun _ => True) ∧ Veridical M3 .w0 (fun _ => True) ∧
    (∀ c, M3.Cont .w0 c → Warranted M3 .w0 (fun _ => True) (fun _ => True) c) ∧
    ¬ EvilArgDiscriminates GoodP BadP .w0 :=
  ⟨supreme311_consistent.1, fun _ _ _ _ _ _ => Iff.rfl,
   fun Y hNE hAll _ => m3_core.A2 Y hNE hAll, m3_all_warranted, evil_arg_not_discriminating⟩

-- Mutante de la paridad: sin ella, ¬A2 convive con garantía de todo (precio: frontera).
theorem abyss_mut_Parity :
    ¬ BrutenessParity M_Carroll_Local .w0 ReqFin ∧ Veridical M_Carroll_Local .w0 ReqFin ∧
    ¬ M_Carroll_Local.AxA2 .w0 ∧ (∀ b, Warranted M_Carroll_Local .w0 ReqFin (fun _ => True) b) :=
  ⟨carroll_restricted_escape.2.2.2.1, carroll_restricted_escape.1,
   carroll_restricted_escape.2.1, carroll_restricted_escape.2.2.1⟩

-- Mutante de la veracidad.
theorem abyss_mut_Veridical :
    BrutenessParity M_Carroll_Local .w0 (fun _ => True) ∧
    ¬ Veridical M_Carroll_Local .w0 (fun _ => True) ∧ ¬ M_Carroll_Local.AxA2 .w0 ∧
    (∀ b, Warranted M_Carroll_Local .w0 (fun _ => True) (fun _ => True) b) := veridical_needed

-- Mutante de la garantía internalista: con Req ≡ False nada interno está garantizado,
-- pero toda creencia tiene garantía externa.
theorem abyss_mut_Internalism :
    BrutenessParity M_Carroll_Local .w0 (fun _ => False) ∧
    Veridical M_Carroll_Local .w0 (fun _ => False) ∧ ¬ M_Carroll_Local.AxA2 .w0 ∧
    (∀ b, WarrantedExt M_Carroll_Local .w0 (fun _ => True) b) ∧
    (∀ b, ¬ Warranted M_Carroll_Local .w0 (fun _ => False) (fun _ => True) b) :=
  ⟨externalist_escape.1, externalist_escape.2.1, externalist_escape.2.2.1,
   externalist_escape.2.2.2, fun _ h => h.1⟩

-- Mutante de la paridad de autofundamentación.
theorem abyss_mut_SelfGroundParity :
    (∃ Y : D3 → Prop, (∃ y, Y y) ∧ (∀ y, Y y → MSelfTot.Cont .w0 y) ∧ SelfGrounds MSelfTot .w0 Y) ∧
    ¬ SelfGroundParity MSelfTot .w0 ∧ ¬ Irreflexive MSelfTot .w0 := by
  refine ⟨selftot_escape.1, selftot_escape.2, fun hI => ?_⟩
  cases selftot_escape.1 with
  | intro Y hY => cases hY.1 with
    | intro y hy => exact hI Y Y hY.2.2 ⟨y, hy, hy⟩

-- La paridad de autofundamentación tampoco es vacía: en M3 (A3) vale trivialmente
-- (no hay autofundamentación) — la premisa no fuerza el colapso por sí sola.
theorem m3_selfground_parity : SelfGroundParity M3 .w0 := by
  intro hS
  cases hS with
  | intro Y hY => cases hY.1 with
    | intro y hy => exact ((m3_core.A3 .w0 Y Y hY.2.2).2.2.2 y hy hy).elim

-- El salto sigue siendo LÓGICAMENTE posible: hay un modelo con ¬A2 y todos los
-- compromisos naturalistas (v3.11); el abismo es su precio epistémico, no su imposibilidad.
theorem abyss_jump_possible : ¬ M_Carroll_Local.AxA2 .w0 := fin_psr_not_enough.2.2.2.2

-- ============================================================
-- 103. TABLA `#print axioms` v3.12 (Lean 4.36.0, teoremas de §97–§102)
-- ============================================================
--   explanatory_demand_collapse              CONSTRUCTIVO (0 axiomas)
--   brute_fact_skeptical_collapse            CONSTRUCTIVO (0 axiomas)
--   carroll_self_undermining                 CONSTRUCTIVO (0 axiomas)
--   carroll_all_cont                         CONSTRUCTIVO (0 axiomas)
--   carroll_restricted_escape                SIN ELECCIÓN (propext, Quot.sound)
--   veridical_needed                         SIN ELECCIÓN (propext)
--   externalist_escape                       SIN ELECCIÓN (propext)
--   oppy_physical_necessary_impossible       CONSTRUCTIVO (0 axiomas)
--   oppy_concedes_ground                     SIN ELECCIÓN (propext, Quot.sound)
--   oppy_no_fix_falls                        CONSTRUCTIVO (0 axiomas)
--   self_ground_collapse                     CONSTRUCTIVO (0 axiomas)
--   selftot_escape                           CONSTRUCTIVO (0 axiomas)
--   privative_refutes_evil_maker             CONSTRUCTIVO (0 axiomas)
--   mirror_refutes_good_maker                CONSTRUCTIVO (0 axiomas)
--   evil_argument_needs_asymmetry            CONSTRUCTIVO (0 axiomas)
--   evil_arg_not_discriminating              SIN ELECCIÓN (propext)
--   atheism_and_science_unwarranted          CONSTRUCTIVO (0 axiomas)
--   abyss_theorem                            CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_sheet                              SIN ELECCIÓN (propext, Quot.sound)
--   m3_all_warranted                         CONSTRUCTIVO (0 axiomas)
--   abyss_consistent                         SIN ELECCIÓN (propext, Quot.sound)
--   abyss_mut_Parity                         SIN ELECCIÓN (propext, Quot.sound)
--   abyss_mut_Veridical                      SIN ELECCIÓN (propext)
--   abyss_mut_Internalism                    SIN ELECCIÓN (propext)
--   abyss_mut_SelfGroundParity               CONSTRUCTIVO (0 axiomas)
--   m3_selfground_parity                     CONSTRUCTIVO (0 axiomas)
--   abyss_jump_possible                      SIN ELECCIÓN (propext)
-- Ningún axioma propio; ningún sorry.

-- ############################################################
-- v3.13 — CostParity y ZAB: de la analogía a la demostración (Ivan t3411u)
-- ############################################################

-- ============================================================
-- 104. ZAB SOBRE PLURALIDADES: ningún corte entre Y y su extensión
-- ============================================================
-- Inclusión de pluralidades contingentes no vacías.
def ContPlural (M : Model) (w0 : M.W) (Y : M.D → Prop) : Prop :=
  (∃ y, Y y) ∧ ∀ y, Y y → M.Cont w0 y

def PluralSub {D : Type} (Y Y' : D → Prop) : Prop := ∀ y, Y y → Y' y

-- Frontera en la jerarquía de inclusión para una exigencia `Req`: Y ⊆ Y' y la
-- exigencia de fundamento cambia entre Y y su extensión Y'.
def InclusionBoundary (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) : Prop :=
  ∃ Y Y', ContPlural M w0 Y ∧ ContPlural M w0 Y' ∧ PluralSub Y Y' ∧ ¬ (Req Y ↔ Req Y')

-- Corte ascendente (el de Carroll): se exige para Y, no para su extensión.
def UpwardCut (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) : Prop :=
  ∃ Y Y', ContPlural M w0 Y ∧ ContPlural M w0 Y' ∧ PluralSub Y Y' ∧ Req Y ∧ ¬ Req Y'

-- ZAB-pluralidades (epistémica, PREMISA NUEVA): cero cortes de exigencia entre una
-- pluralidad contingente y cualquier extensión contingente suya.
def PluralZAB (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) : Prop :=
  ∀ Y Y', ContPlural M w0 Y → ContPlural M w0 Y' → PluralSub Y Y' → (Req Y ↔ Req Y')

-- ZAB-pluralidades (ontológica, PREMISA NUEVA): el rol "tener fundamento" no se
-- corta entre una pluralidad contingente y su extensión.
def PluralZABG (M : Model) (w0 : M.W) : Prop :=
  ∀ Y Y', ContPlural M w0 Y → ContPlural M w0 Y' → PluralSub Y Y' →
    ((∃ X, M.G w0 X Y) ↔ (∃ X, M.G w0 X Y'))

-- Unión de dos pluralidades contingentes: contingente y no vacía.
theorem contPlural_union (M : Model) (w0 : M.W) (Y Y' : M.D → Prop)
    (h : ContPlural M w0 Y) (h' : ContPlural M w0 Y') :
    ContPlural M w0 (fun z => Y z ∨ Y' z) :=
  ⟨match h.1 with | ⟨y, hy⟩ => ⟨y, Or.inl hy⟩,
   fun y hy => match hy with | Or.inl a => h.2 y a | Or.inr b => h'.2 y b⟩

-- (A) La paridad de §97 ES la ZAB-pluralidades (0 axiomas): el puente pasa por la unión.
theorem parity_iff_pluralZAB (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) :
    BrutenessParity M w0 Req ↔ PluralZAB M w0 Req := by
  constructor
  · intro hP Y Y' h h' _
    exact hP Y Y' h.1 h.2 h'.1 h'.2
  · intro hZ Y Y' hNE hC hNE' hC'
    have hU := contPlural_union M w0 Y Y' ⟨hNE, hC⟩ ⟨hNE', hC'⟩
    exact (hZ Y _ ⟨hNE, hC⟩ hU (fun _ h => Or.inl h)).trans
      (hZ Y' _ ⟨hNE', hC'⟩ hU (fun _ h => Or.inr h)).symm

-- (B) Precio de la paridad = frontera de inclusión = negar ZAB-pluralidades.
theorem upward_cut_gives_cost (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop)
    (h : UpwardCut M w0 Req) : CostParity M w0 Req :=
  match h with
  | ⟨Y, Y', hY, hY', _, hR, hN⟩ => ⟨Y, Y', hY.1, hY.2, hY'.1, hY'.2, hR, hN⟩

theorem boundary_not_pluralZAB (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) :
    InclusionBoundary M w0 Req → ¬ PluralZAB M w0 Req :=
  fun ⟨Y, Y', hY, hY', hS, hN⟩ hZ => hN (hZ Y Y' hY hY' hS)

theorem cost_not_pluralZAB (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop)
    (h : CostParity M w0 Req) : ¬ PluralZAB M w0 Req :=
  match h with
  | ⟨Y, Y', a, b, c, d, hR, hN⟩ => fun hZ =>
      hN (((parity_iff_pluralZAB M w0 Req).mpr hZ Y Y' a b c d).mp hR)

-- Clásico: si la ZAB-pluralidades falla, hay frontera de inclusión.
theorem not_pluralZAB_boundary (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop)
    (h : ¬ PluralZAB M w0 Req) : InclusionBoundary M w0 Req :=
  Classical.byContradiction fun hB => h fun Y Y' hY hY' hS =>
    Classical.byContradiction fun hN => hB ⟨Y, Y', hY, hY', hS, hN⟩

-- Clásico: si la ZAB-pluralidades falla, se paga CostParity.
theorem not_pluralZAB_cost (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop)
    (h : ¬ PluralZAB M w0 Req) : CostParity M w0 Req := by
  apply Classical.byContradiction
  intro hC
  apply h
  apply (parity_iff_pluralZAB M w0 Req).mp
  intro Y Y' hNE hC1 hNE' hC2
  constructor
  · intro hR
    exact Classical.byContradiction fun hN => hC ⟨Y, Y', hNE, hC1, hNE', hC2, hR, hN⟩
  · intro hR
    exact Classical.byContradiction fun hN => hC ⟨Y', Y, hNE', hC2, hNE, hC1, hR, hN⟩

-- (3) EQUIVALENCIA DE PRECIOS (ambas direcciones; ⇐ clásica):
-- pagar CostParity ⇔ negar ZAB-pluralidades ⇔ trazar una frontera de inclusión.
theorem carroll_cost_eq_zab (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) :
    (CostParity M w0 Req ↔ ¬ PluralZAB M w0 Req) ∧
    (InclusionBoundary M w0 Req ↔ ¬ PluralZAB M w0 Req) :=
  ⟨⟨cost_not_pluralZAB M w0 Req, not_pluralZAB_cost M w0 Req⟩,
   ⟨boundary_not_pluralZAB M w0 Req, not_pluralZAB_boundary M w0 Req⟩⟩

-- ============================================================
-- 105. LA FRONTERA DE CARROLL ES ARBITRARIA (en el sentido de ZAB-pluralidades)
-- ============================================================
-- Cada etapa finita se extiende sin corte: añadir un contingente a una pluralidad
-- exigida da otra exigida (0 axiomas). El corte no está en ninguna etapa finita.
theorem reqFin_extends (Y : Nat → Prop) (h : ReqFin Y) (k : Nat) :
    ReqFin (fun y => Y y ∨ y = k) := by
  cases h.2 with
  | intro l hl =>
    refine ⟨⟨k, Or.inr rfl⟩, k :: l, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · cases hy with
      | inl a => exact List.mem_cons_of_mem k ((hl y).mp a)
      | inr e => rw [e]; exact List.mem_cons_self
    · cases List.mem_cons.mp hy with
      | inl e => exact Or.inr e
      | inr m => exact Or.inl ((hl y).mpr m)

-- (1) `carroll_boundary_is_arbitrary`: en `M_Carroll_Local` con la exigencia
-- restringida `ReqFin`:
--  (a) hay un corte ascendente {0} ⊆ totalidad (exigida / no exigida);
--  (b) ninguna etapa finita lo marca (toda extensión finita sigue exigida);
--  (c) por tanto viola la ZAB-pluralidades (corte sin razón entre Y y su extensión);
--  (d) y la ZAB modal de §91 NO lo ve: vale en ese mismo modelo (vacuamente,
--      porque no hay ser a se).
theorem carroll_boundary_is_arbitrary :
    UpwardCut M_Carroll_Local .w0 ReqFin ∧
    (∀ Y, ReqFin Y → ∀ k, ReqFin (fun y => Y y ∨ y = k)) ∧
    ¬ PluralZAB M_Carroll_Local .w0 ReqFin ∧
    ZeroArbitraryBoundary M_Carroll_Local .w0 := by
  have hTot : ¬ ReqFin (M_Carroll_Local.Cont .w0) := fun h =>
    match h.2 with
    | ⟨l, hl⟩ => Nat.not_succ_le_self _ (mem_le_listSum l _ ((hl _).mp (carroll_all_cont _)))
  have h0 : ReqFin (fun y => y = (0 : Nat)) :=
    ⟨⟨_, rfl⟩, [0], fun y => ⟨fun e => by rw [e]; exact List.mem_singleton.mpr rfl,
      fun h => List.mem_singleton.mp h⟩⟩
  have hCut : UpwardCut M_Carroll_Local .w0 ReqFin :=
    ⟨fun y => y = (0 : Nat), M_Carroll_Local.Cont .w0, ⟨⟨_, rfl⟩, fun y _ => carroll_all_cont y⟩,
     ⟨⟨_, carroll_all_cont 0⟩, fun _ h => h⟩, fun y _ => carroll_all_cont y, h0, hTot⟩
  exact ⟨hCut, reqFin_extends, cost_not_pluralZAB _ _ _ (upward_cut_gives_cost _ _ _ hCut),
    carroll_zab⟩

-- (2) `carroll_escape_violates_zab` (0 axiomas). Forma general: veracidad + ¬A2 +
-- una creencia contingente garantizada + ZAB-pluralidades ⇒ ⊥.
theorem escape_violates_pluralZAB (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop)
    (Evid : M.D → Prop) (hVer : Veridical M w0 Req) (hNo : ¬ M.AxA2 w0)
    (b : M.D) (hb : M.Cont w0 b) (hW : Warranted M w0 Req Evid b)
    (hZ : PluralZAB M w0 Req) : False :=
  carroll_self_undermining M w0 Req Evid b ((parity_iff_pluralZAB M w0 Req).mpr hZ) hVer hb hW hNo

-- Forma concreta: la salida de §97 tal como está enunciada, más ZAB-pluralidades, ⇒ ⊥.
theorem carroll_escape_violates_zab
    (hE : Veridical M_Carroll_Local .w0 ReqFin ∧ ¬ M_Carroll_Local.AxA2 .w0 ∧
      (∀ b, Warranted M_Carroll_Local .w0 ReqFin (fun _ => True) b) ∧
      ¬ BrutenessParity M_Carroll_Local .w0 ReqFin ∧ CostParity M_Carroll_Local .w0 ReqFin)
    (hZ : PluralZAB M_Carroll_Local .w0 ReqFin) : False :=
  escape_violates_pluralZAB M_Carroll_Local .w0 ReqFin (fun _ => True) hE.1 hE.2.1 (0 : Nat)
    (carroll_all_cont 0) (hE.2.2.1 (0 : Nat)) hZ

-- Corolario: la ZAB-pluralidades es incompatible con la salida tal como está probada.
theorem carroll_escape_not_pluralZAB : ¬ PluralZAB M_Carroll_Local .w0 ReqFin :=
  carroll_escape_violates_zab carroll_restricted_escape

-- ============================================================
-- 106. ZAB-PLURALIDADES ONTOLÓGICA y su relación con la ZAB modal de §91
-- ============================================================
-- La versión ontológica es la epistémica con Req := "tiene fundamento" (definicional).
theorem pluralZABG_is_pluralZAB (M : Model) (w0 : M.W) :
    PluralZABG M w0 ↔ PluralZAB M w0 (fun Y => ∃ X, M.G w0 X Y) := Iff.rfl

-- Con ZAB-pluralidades, UNA pluralidad contingente fundada basta para A2 (0 axiomas).
theorem pluralZABG_forces_A2 (M : Model) (w0 : M.W) (hZ : PluralZABG M w0)
    (h : ∃ Y0, ContPlural M w0 Y0 ∧ ∃ X, M.G w0 X Y0) : M.AxA2 w0 := by
  intro Y hNE hC
  cases h with
  | intro Y0 h =>
    have hU := contPlural_union M w0 Y0 Y h.1 ⟨hNE, hC⟩
    exact (hZ Y _ ⟨hNE, hC⟩ hU (fun _ h => Or.inr h)).mpr
      ((hZ Y0 _ h.1 hU (fun _ h => Or.inl h)).mp h.2)

-- A2 da ZAB-pluralidades trivialmente (0 axiomas).
theorem a2_pluralZABG (M : Model) (w0 : M.W) (h2 : M.AxA2 w0) : PluralZABG M w0 :=
  fun Y Y' hY hY' _ => ⟨fun _ => h2 Y' hY'.1 hY'.2, fun _ => h2 Y hY.1 hY.2⟩

-- Carroll (con PSR finito) viola la ZAB-pluralidades ontológica (0 axiomas):
-- su corte "fundado / no fundado" está entre lo finito y la totalidad.
theorem carroll_not_pluralZABG : ¬ PluralZABG M_Carroll_Local .w0 := fun hZ =>
  fin_psr_not_enough.2.2.2.2 (pluralZABG_forces_A2 _ _ hZ
    ⟨fun y => y ∈ [(0 : Nat)], ⟨⟨(0 : Nat), List.mem_singleton.mpr rfl⟩, fun y _ => carroll_all_cont y⟩,
     fin_psr_not_enough.1 [(0 : Nat)] ⟨(0 : Nat), List.mem_singleton.mpr rfl⟩
       (fun y _ => carroll_all_cont y)⟩)

-- (4a) ZAB modal + un ser a se ⇒ ZAB-pluralidades (0 axiomas).
theorem zab_ase_gives_pluralZABG (M : Model) (w0 : M.W) (hZ : ZeroArbitraryBoundary M w0)
    (hx : ∃ x, M.NecExConstructive w0 x) : PluralZABG M w0 := by
  cases hx with
  | intro x hx =>
    exact fun Y Y' hY hY' _ => ⟨fun _ => ((hZ x x hx hx 0 w0 rfl).2 Y' hY'.1 hY'.2).1,
      fun _ => ((hZ x x hx hx 0 w0 rfl).2 Y hY.1 hY.2).1⟩

-- (4b) MUTANTE: la ZAB modal SOLA no implica la ZAB-pluralidades (Carroll: vale la
-- primera, vacuamente, y falla la segunda). No se deriva sin un ser a se, y el ser
-- a se es justo lo que Carroll niega.
theorem zab_not_implies_pluralZABG :
    ZeroArbitraryBoundary M_Carroll_Local .w0 ∧ ¬ PluralZABG M_Carroll_Local .w0 ∧
    ¬ PluralZAB M_Carroll_Local .w0 ReqFin :=
  ⟨carroll_zab, carroll_not_pluralZABG, carroll_escape_not_pluralZAB⟩

-- (4c) Tampoco al revés: MMcEar cumple ZAB-pluralidades (por A2) pero no la ZAB modal.
theorem pluralZABG_not_implies_zab :
    PluralZABG MMcEar .w0 ∧ ¬ ZeroArbitraryBoundary MMcEar .w0 :=
  ⟨a2_pluralZABG MMcEar .w0 mcear_primitives.p2, mcear_not_zab⟩

-- (4d) Resumen de la relación: independientes en general; coinciden en su efecto
-- cuando hay un ser a se (ZAB ∧ ∃ a se ⇒ PluralZABG) y PluralZABG ∧ "algo fundado"
-- ⇒ A2. Derivación desde la ZAB modal sólo con un ser a se (circular frente a Carroll).
theorem zab_pluralZAB_relation :
    type_of% zab_ase_gives_pluralZABG ∧ type_of% zab_not_implies_pluralZABG ∧
    type_of% pluralZABG_not_implies_zab ∧ type_of% pluralZABG_forces_A2 :=
  ⟨zab_ase_gives_pluralZABG, zab_not_implies_pluralZABG, pluralZABG_not_implies_zab,
   pluralZABG_forces_A2⟩

-- Con ZAB-pluralidades, negar A2 es nihilismo explicativo TOTAL: ninguna pluralidad
-- contingente tiene fundamento, ni siquiera local o finita (0 axiomas).
theorem pluralZABG_brute_nihilism (M : Model) (w0 : M.W) (hZ : PluralZABG M w0)
    (hNo : ¬ M.AxA2 w0) : ∀ Y, ContPlural M w0 Y → ¬ ∃ X, M.G w0 X Y :=
  fun Y hY hG => hNo (pluralZABG_forces_A2 M w0 hZ ⟨Y, hY, hG⟩)

-- ============================================================
-- 107. TEOREMA DEL ABISMO v3.13 (paridad reformulada como ZAB-pluralidades)
-- ============================================================
-- Igual que `abyss_theorem`, con la paridad sustituida por su equivalente
-- `PluralZAB`; la rama del hecho bruto se refuerza: con la ZAB-pluralidades
-- ontológica, ¬A2 obliga a que NADA contingente tenga fundamento.
theorem abyss_theorem_v313 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (Req : (M.D → Prop) → Prop) (Evid : M.D → Prop)
    (hPZ : PluralZAB M w0 Req) (hVer : Veridical M w0 Req) :
    (∃ u, Profile311 M w0 ST Chancy Agential K Bad Wills u ∧
        ∀ v, Profile311 M w0 ST Chancy Agential K Bad Wills v → v = u) ∨
    (¬ M.AxA2 w0 ∧ (∀ b, M.Cont w0 b → ¬ Warranted M w0 Req Evid b) ∧
        (PluralZABG M w0 → ∀ Y, ContPlural M w0 Y → ¬ ∃ X, M.G w0 X Y)) ∨
    ¬ M.AxA3 ∨
    ¬ STPrem M w0 ST st ∨
    ¬ GDG M w0 ∨
    ¬ ChanceNeedsST M w0 ST Chancy ∨
    ¬ ZeroArbitraryBoundary M w0 ∨
    (¬ Dichotomy M w0 Chancy Agential ∧
        ∃ u, FirstGround M w0 ST Chancy (fun _ => True) u ∧
          ∀ v, FirstGround M w0 ST Chancy (fun _ => True) v → v = u) ∨
    ¬ PracticalKnowledge2 M w0 K Agential ∨
    (¬ PrivativeTheory Good Bad ∧
        (EvilArgDiscriminates Good Bad w0 → ∀ g, Good g → ¬ g w0)) ∨
    ¬ EndsPositive M w0 Good Wills :=
  match abyss_theorem M w0 ST st Chancy Agential K Good Bad Wills Req Evid
      ((parity_iff_pluralZAB M w0 Req).mpr hPZ) hVer with
  | Or.inl h => Or.inl h
  | Or.inr (Or.inl h) =>
      Or.inr (Or.inl ⟨h.1, h.2, fun hZ => pluralZABG_brute_nihilism M w0 hZ h.1⟩)
  | Or.inr (Or.inr h) => Or.inr (Or.inr h)

-- FICHA v3.13: la de v3.12 más el cierre del vínculo CostParity ↔ ZAB-pluralidades.
theorem abyss_sheet_v313 :
    type_of% abyss_sheet ∧
    type_of% carroll_boundary_is_arbitrary ∧
    type_of% carroll_escape_violates_zab ∧
    type_of% carroll_cost_eq_zab ∧
    type_of% parity_iff_pluralZAB ∧
    type_of% pluralZABG_brute_nihilism ∧
    type_of% zab_pluralZAB_relation :=
  ⟨abyss_sheet, carroll_boundary_is_arbitrary, carroll_escape_violates_zab, carroll_cost_eq_zab,
   parity_iff_pluralZAB, pluralZABG_brute_nihilism, zab_pluralZAB_relation⟩

-- ============================================================
-- 108. CONSISTENCIA y MUTANTES de las premisas nuevas
-- ============================================================
-- Todas las premisas v3.11 + ZAB modal + ZAB-pluralidades (ambas) + veracidad son
-- satisfacibles juntas en M3 (valores no triviales).
theorem abyss_consistent_v313 :
    Premises311 M3 .w0 ST_a .a ChM3 AgM3 (KTruth M3) GoodP BadP WillsTop ∧
    PluralZAB M3 .w0 (fun _ => True) ∧ PluralZABG M3 .w0 ∧ Veridical M3 .w0 (fun _ => True) ∧
    (∀ c, M3.Cont .w0 c → Warranted M3 .w0 (fun _ => True) (fun _ => True) c) :=
  ⟨abyss_consistent.1, fun _ _ _ _ _ => Iff.rfl, a2_pluralZABG M3 .w0 m3_core.A2,
   abyss_consistent.2.2.1, abyss_consistent.2.2.2.1⟩

-- Mutante de PluralZAB (epistémica): sin ella, ¬A2 convive con garantía de todo.
theorem abyss_mut_PluralZAB :
    ¬ PluralZAB M_Carroll_Local .w0 ReqFin ∧ Veridical M_Carroll_Local .w0 ReqFin ∧
    ¬ M_Carroll_Local.AxA2 .w0 ∧ (∀ b, Warranted M_Carroll_Local .w0 ReqFin (fun _ => True) b) :=
  ⟨carroll_escape_not_pluralZAB, abyss_mut_Parity.2.1, abyss_mut_Parity.2.2.1,
   abyss_mut_Parity.2.2.2⟩

-- Mutante de PluralZABG (ontológica): sin ella, ¬A2 convive con explicación finita
-- (PSR_fin) y con la ZAB modal.
theorem abyss_mut_PluralZABG :
    ¬ PluralZABG M_Carroll_Local .w0 ∧ ZeroArbitraryBoundary M_Carroll_Local .w0 ∧
    PSR_fin M_Carroll_Local .w0 ∧ ¬ M_Carroll_Local.AxA2 .w0 :=
  ⟨carroll_not_pluralZABG, carroll_zab, fin_psr_not_enough.1, fin_psr_not_enough.2.2.2.2⟩

-- ============================================================
-- 109. TABLA `#print axioms` v3.13 (Lean 4.36.0, teoremas de §104–§108)
-- ============================================================
--   contPlural_union                         CONSTRUCTIVO (0 axiomas)
--   parity_iff_pluralZAB                     CONSTRUCTIVO (0 axiomas)
--   upward_cut_gives_cost                    CONSTRUCTIVO (0 axiomas)
--   boundary_not_pluralZAB                   CONSTRUCTIVO (0 axiomas)
--   cost_not_pluralZAB                       CONSTRUCTIVO (0 axiomas)
--   not_pluralZAB_boundary                   CLÁSICO (propext, Classical.choice, Quot.sound)
--   not_pluralZAB_cost                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   carroll_cost_eq_zab                      CLÁSICO (propext, Classical.choice, Quot.sound)
--   reqFin_extends                           SIN ELECCIÓN (propext)
--   carroll_boundary_is_arbitrary            SIN ELECCIÓN (propext)
--   escape_violates_pluralZAB                CONSTRUCTIVO (0 axiomas)
--   carroll_escape_violates_zab              CONSTRUCTIVO (0 axiomas)
--   carroll_escape_not_pluralZAB             SIN ELECCIÓN (propext, Quot.sound)
--   pluralZABG_is_pluralZAB                  CONSTRUCTIVO (0 axiomas)
--   pluralZABG_forces_A2                     CONSTRUCTIVO (0 axiomas)
--   a2_pluralZABG                            CONSTRUCTIVO (0 axiomas)
--   carroll_not_pluralZABG                   SIN ELECCIÓN (propext)
--   zab_ase_gives_pluralZABG                 CONSTRUCTIVO (0 axiomas)
--   zab_not_implies_pluralZABG               SIN ELECCIÓN (propext, Quot.sound)
--   pluralZABG_not_implies_zab               CONSTRUCTIVO (0 axiomas)
--   zab_pluralZAB_relation                   SIN ELECCIÓN (propext, Quot.sound)
--   pluralZABG_brute_nihilism                CONSTRUCTIVO (0 axiomas)
--   abyss_theorem_v313                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_sheet_v313                         CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_consistent_v313                    SIN ELECCIÓN (propext, Quot.sound)
--   abyss_mut_PluralZAB                      SIN ELECCIÓN (propext, Quot.sound)
--   abyss_mut_PluralZABG                     SIN ELECCIÓN (propext)
-- Ningún axioma propio; ningún sorry.

-- ############################################################
-- v3.14 — TENAZA (buena fundación + PSR local), ZAB como invariancia por
-- automorfismos, externismo (Safety), Law con dependencia asimétrica y testigo
-- infinito sin Demiurgo finito (Ivan t3412u/t3413u)
-- ############################################################

-- ============================================================
-- 110. TENAZA: WellFounded + PSR individual ⇒ ser necesario (sin A2, sin J_agg,
--      sin paridad). Conecta §17 (wf_path), §35/§42 (finitismo) y §89.
-- ============================================================
-- PSR individual sobre la fundamentación singular inducida por G (§17).
def IndPSR (M : Model) (w0 : M.W) : Prop := PSR_sing M w0 (inducedSG M w0)

-- Contingencia de lo físico (la de NaturalistCommitments, §34): todo ST es contingente.
def STCont (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop := ∀ x, ST w0 x → M.Cont w0 x

-- LocalPSR (§89) + A3 + "todo contingente es físico" ⇒ PSR individual (0 axiomas).
theorem localPSR_gives_indPSR (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (hL : LocalPSR M w0 ST) (h3 : M.AxA3) (hAll : ∀ y, M.Cont w0 y → ST w0 y) :
    IndPSR M w0 := fun y hy =>
  match hL y (hAll y hy) hy with
  | ⟨X, hX, x, hx, _⟩ => ⟨x, ⟨X, _, hX, hx, rfl⟩, (h3 w0 X _ hX).2.1 x hx⟩

-- TENAZA constructiva (0 axiomas): WF + PSR individual + un contingente ⇒
-- ¬¬∃ ser existente y necesario (constructivo). Sin A2, sin J_agg, sin paridad.
theorem tenaza_constructive (M : Model) (w0 : M.W) (st : M.D)
    (hWF : WellFounded (inducedSG M w0)) (hP : IndPSR M w0) (hst : M.Cont w0 st) :
    ¬¬ ∃ x, M.E w0 x ∧ M.NecExConstructive w0 x :=
  wf_path_constructive M w0 _ hWF hP ⟨st, hst.1⟩

-- TENAZA (clásica en la extracción del testigo): existe un ser necesario y, si lo
-- físico es contingente, ese ser NO es físico.
theorem tenaza (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hWF : WellFounded (inducedSG M w0)) (hP : IndPSR M w0) (hst : M.Cont w0 st) :
    ∃ x, M.NecEx w0 x ∧ (STCont M w0 ST → ¬ ST w0 x) :=
  match wf_path_classical M w0 _ hWF hP ⟨st, hst.1⟩ with
  | ⟨x, hx⟩ => ⟨x, hx, fun hSC hS => necEx_not_cont M w0 x hx (hSC x hS)⟩

-- TENAZA NATURALISTA (0 axiomas): con la LocalPSR de Carroll (fundamento FÍSICO),
-- WF y contingencia de lo físico (ni siquiera hace falta A3), un solo contingente físico basta para ⊥.
-- La cadena de fundamentos físicos debería tener un mínimo, y ese mínimo físico
-- sería contingente y tendría a su vez fundamento físico.
theorem tenaza_naturalist (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hWF : WellFounded (inducedSG M w0)) (hL : LocalPSR M w0 ST)
    (hSC : STCont M w0 ST) (hst : ST w0 st) : False := by
  have key : ∀ y, Acc (inducedSG M w0) y → ST w0 y → False := by
    intro y hacc
    induction hacc with
    | intro y _ ih =>
      intro hy
      cases hL y hy (hSC y hy) with
      | intro X h => cases h.2 with
        | intro x hx => exact ih x ⟨X, _, h.1, hx.1, rfl⟩ hx.2
  exact key st (hWF.apply st) hst

-- M_Carroll_Local es un regreso descendente sin base: n+1 fundamenta a n (0 ax.).
theorem carroll_descending (n : Nat) : inducedSG M_Carroll_Local .w0 (n + 1) n :=
  ⟨fun x => x = n + 1, fun y => y = n,
   ⟨rfl, [n], ⟨n, List.mem_singleton.mpr rfl⟩,
    fun y => ⟨fun e => by rw [e]; exact List.mem_singleton.mpr rfl, fun h => List.mem_singleton.mp h⟩,
    fun x => by
      show x = n + 1 ↔ x = listSum [n] + 1
      have e : listSum [n] = n := by simp [listSum]
      rw [e]⟩, rfl, rfl⟩

-- `carroll_local_not_wellfounded`: la fundamentación de Carroll NO es bien fundada.
theorem carroll_local_not_wellfounded : ¬ WellFounded (inducedSG M_Carroll_Local .w0) :=
  fun hWF => tenaza_naturalist M_Carroll_Local .w0 ST_all (0 : Nat) hWF
    carroll_local_consistent.1.locPSR (fun y _ => carroll_all_cont y) trivial

-- Conexión con §35: el regreso de Carroll es una cadena descendente infinita, y
-- todo orden causal que contenga su fundamentación viola Patchwork causal.
theorem carroll_chain : ∃ s : Nat → Nat, ∀ n, inducedSG M_Carroll_Local .w0 (s (n + 1)) (s n) :=
  ⟨fun n => n, carroll_descending⟩

theorem carroll_violates_causal_patchwork (r : Nat → Nat → Prop)
    (hSub : ∀ x y, inducedSG M_Carroll_Local .w0 x y → r x y) : ¬ CausalPatchwork r :=
  fun hP => causal_no_descending_chain r hP ⟨fun n => n, fun n => hSub _ _ (carroll_descending n)⟩

-- Conexión con §42 (recombinación fina): si el regreso de Carroll se realiza como
-- pasado infinito de un marco de parches legal, con recombinación y segador
-- localmente posible, contradicción. El PUENTE `hEmbed` es premisa explícita.
theorem carroll_regress_vs_recombination (F : PatchFrame) (hL : Lawful F) (hR : Recombination F)
    (hLoc : LocallyPossible F .grim)
    (hEmbed : (∃ s : Nat → Nat, ∀ n, inducedSG M_Carroll_Local .w0 (s (n + 1)) (s n)) →
      ∃ w, F.InfPast w) : False :=
  fine_patchwork_no_infinite_past F hL hR hLoc (hEmbed carroll_chain)

-- Forma general del puente: Patchwork causal sobre un orden que contiene la
-- fundamentación ⇒ WellFounded (clásico: elección dependiente, §35).
theorem patchwork_gives_wf (M : Model) (w0 : M.W) (r : M.D → M.D → Prop)
    (hP : CausalPatchwork r) (hSub : ∀ x y, inducedSG M w0 x y → r x y) :
    WellFounded (inducedSG M w0) :=
  wf_sub hSub (causal_finitism r hP)

-- `carroll_two_abysses` (clásico): para quien sostiene contingencia de lo
-- físico y un contingente físico, o la fundamentación NO es bien fundada (regreso
-- actual infinito, que viola Patchwork causal en todo orden que la contenga), o
-- hay un INDIVIDUO físico contingente concreto sin fundamento físico local.
theorem carroll_two_abysses (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hSC : STCont M w0 ST) (hst : ST w0 st) :
    (¬ WellFounded (inducedSG M w0) ∧
        ∀ r : M.D → M.D → Prop, (∀ x y, inducedSG M w0 x y → r x y) → ¬ CausalPatchwork r) ∨
    (∃ y, ST w0 y ∧ M.Cont w0 y ∧
        ¬ ∃ X, M.G w0 X (fun z => z = y) ∧ ∃ x, X x ∧ ST w0 x) := by
  cases Classical.em (WellFounded (inducedSG M w0)) with
  | inr hN => exact Or.inl ⟨hN, fun r hSub hP => hN (patchwork_gives_wf M w0 r hP hSub)⟩
  | inl hWF =>
    refine Or.inr (Classical.byContradiction fun hNo => ?_)
    exact tenaza_naturalist M w0 ST st hWF
      (fun y hy hc => Classical.byContradiction fun hn => hNo ⟨y, hy, hc, hn⟩) hSC hst

-- Mutante de WF: Carroll (LocalPSR, A3, todo contingente, sin necesario, ¬WF).
theorem tenaza_mut_WF :
    LocalPSR M_Carroll_Local .w0 ST_all ∧ M_Carroll_Local.AxA3 ∧
    STCont M_Carroll_Local .w0 ST_all ∧ ¬ WellFounded (inducedSG M_Carroll_Local .w0) ∧
    ¬ ∃ z, M_Carroll_Local.NecEx .w0 z :=
  ⟨carroll_local_consistent.1.locPSR, fin_psr_not_enough.2.2.1, fun y _ => carroll_all_cont y,
   carroll_local_not_wellfounded, fin_psr_not_enough.2.2.2.1⟩

-- Mutante de LocalPSR: hechos brutos individuales con G vacío (WF trivial).
def M_BruteWF : Model where
  W := W2
  R := fun _ _ => True
  D := Nat
  E := E_hume
  G := fun _ _ _ => False

theorem tenaza_mut_LocalPSR :
    WellFounded (inducedSG M_BruteWF .w0) ∧ M_BruteWF.AxA3 ∧
    STCont M_BruteWF .w0 ST_all ∧ ¬ LocalPSR M_BruteWF .w0 ST_all ∧
    ¬ ∃ z, M_BruteWF.NecEx .w0 z := by
  have hc : ∀ y : Nat, M_BruteWF.Cont .w0 y := fun _ => ⟨trivial, .w1, trivial, fun h => h⟩
  refine ⟨⟨fun y => Acc.intro y fun x hx => ?_⟩, fun _ _ _ h => h.elim, fun y _ => hc y,
    fun hL => ?_, fun ⟨z, hz⟩ => hz.2 .w1 trivial⟩
  · cases hx with | intro X h => cases h with | intro Y h => exact h.1.elim
  · cases hL (0 : Nat) trivial (hc 0) with | intro X h => exact h.1

-- Consistencia de la tenaza con valores teístas: M3 (WF, PSR individual, A3, ∃ ser
-- necesario no físico).
theorem tenaza_consistent :
    WellFounded (inducedSG M3 .w0) ∧ IndPSR M3 .w0 ∧ M3.Cont .w0 .a ∧
    M3.NecEx .w0 .u ∧ ¬ ST_a .w0 .u := by
  refine ⟨m3_inducedSG_wf, fun y hy => ?_, m3_cont_a, ⟨trivial, fun v _ => by cases v <;> exact trivial⟩,
    fun h => ?_⟩
  · refine ⟨.u, ⟨fun x => x = .u, fun z => z = y, ⟨fun _ => Iff.rfl, ⟨y, rfl⟩, fun z hz => ?_⟩,
      rfl, rfl⟩, trivial⟩
    rw [hz]
    refine ⟨hy.1, fun e => ?_⟩
    rw [e] at hy
    exact m3_not_cont_u _ hy
  · exact m3_not_cont_u _ (st_implies_cont_derived M3 .w0 ST_a .a m3_stprem_a.1 m3_stprem_a.2 .u h)

-- ============================================================
-- 111. ZAB COMO INVARIANCIA POR AUTOMORFISMOS ("Erlangen")
-- ============================================================
-- Automorfismo de un modelo: biyecciones de W y D que preservan R, E y G.
structure Aut (M : Model) where
  fW : M.W → M.W
  gW : M.W → M.W
  fD : M.D → M.D
  gD : M.D → M.D
  lW : ∀ w, gW (fW w) = w
  rW : ∀ w, fW (gW w) = w
  lD : ∀ x, gD (fD x) = x
  rD : ∀ x, fD (gD x) = x
  pR : ∀ w v, M.R w v ↔ M.R (fW w) (fW v)
  pE : ∀ w x, M.E w x ↔ M.E (fW w) (fD x)
  pG : ∀ w (X Y : M.D → Prop), M.G w X Y ↔ M.G (fW w) (fun z => X (gD z)) (fun z => Y (gD z))

-- Predicado sobre individuos INVARIANTE (no arbitrario) respecto de w0: lo
-- preservan todos los automorfismos que fijan w0. Sobre mundos: todos.
def InvD (M : Model) (w0 : M.W) (P : M.D → Prop) : Prop :=
  ∀ a : Aut M, a.fW w0 = w0 → ∀ x, P x ↔ P (a.fD x)
def InvW (M : Model) (P : M.W → Prop) : Prop := ∀ a : Aut M, ∀ w, P w ↔ P (a.fW w)
def InvPl (M : Model) (w0 : M.W) (Req : (M.D → Prop) → Prop) : Prop :=
  ∀ a : Aut M, a.fW w0 = w0 → ∀ Y, Req Y ↔ Req (fun z => Y (a.gD z))

-- Frontera / parámetro ARBITRARIO = predicado no invariante.
def ArbitraryD (M : Model) (w0 : M.W) (P : M.D → Prop) : Prop := ¬ InvD M w0 P
def ArbitraryW (M : Model) (P : M.W → Prop) : Prop := ¬ InvW M P

-- Teorema general (0 axiomas): un predicado invariante no distingue elementos de
-- la misma órbita.
theorem inv_same_orbit (M : Model) (w0 : M.W) (P : M.D → Prop) (hP : InvD M w0 P)
    (a : Aut M) (ha : a.fW w0 = w0) (x y : M.D) (hxy : a.fD x = y) : P x ↔ P y := by
  rw [← hxy]; exact hP a ha x

-- Pequeño lenguaje DEFINIBLE desde la estructura en w0: contingente, necesario,
-- fundado, y cierre por ¬ y ∧.
inductive DFml where
  | cont | nec | grounded
  | neg (φ : DFml)
  | conj (φ ψ : DFml)

def DFml.eval (M : Model) (w0 : M.W) : DFml → M.D → Prop
  | .cont, x => M.Cont w0 x
  | .nec, x => M.NecEx w0 x
  | .grounded, x => ∃ X, M.G w0 X (fun z => z = x)
  | .neg φ, x => ¬ φ.eval M w0 x
  | .conj φ ψ, x => φ.eval M w0 x ∧ ψ.eval M w0 x

theorem cont_inv (M : Model) (w0 : M.W) : InvD M w0 (M.Cont w0) := by
  intro a ha x
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := (a.pE w0 x).mp h.1; rw [ha] at this; exact this
    · cases h.2 with
      | intro v hv =>
        refine ⟨a.fW v, ?_, fun hE => hv.2 ((a.pE v x).mpr hE)⟩
        have := (a.pR w0 v).mp hv.1; rw [ha] at this; exact this
  · intro h
    refine ⟨?_, ?_⟩
    · have e := a.pE w0 x; rw [ha] at e; exact e.mpr h.1
    · cases h.2 with
      | intro v hv =>
        refine ⟨a.gW v, ?_, fun hE => hv.2 ?_⟩
        · have e := a.pR w0 (a.gW v); rw [ha, a.rW] at e; exact e.mpr hv.1
        · have e := a.pE (a.gW v) x; rw [a.rW] at e; exact e.mp hE

theorem nec_inv (M : Model) (w0 : M.W) : InvD M w0 (M.NecEx w0) := by
  intro a ha x
  constructor
  · intro h
    refine ⟨?_, fun v hv => ?_⟩
    · have := (a.pE w0 x).mp h.1; rw [ha] at this; exact this
    · have e := a.pR w0 (a.gW v); rw [ha, a.rW] at e
      have e2 := a.pE (a.gW v) x; rw [a.rW] at e2
      exact e2.mp (h.2 _ (e.mpr hv))
  · intro h
    refine ⟨?_, fun v hv => ?_⟩
    · have e := a.pE w0 x; rw [ha] at e; exact e.mpr h.1
    · have e := (a.pR w0 v).mp hv; rw [ha] at e
      exact (a.pE v x).mpr (h.2 _ e)

theorem grounded_inv (M : Model) (w0 : M.W) :
    InvD M w0 (fun x => ∃ X, M.G w0 X (fun z => z = x)) := by
  intro a ha x
  have hS : (fun z => a.gD z = x) = (fun z => z = a.fD x) := funext fun z =>
    propext ⟨fun e => by rw [← e, a.rD], fun e => by rw [e, a.lD]⟩
  constructor
  · intro h
    cases h with
    | intro X hX =>
      have e := (a.pG w0 X _).mp hX
      rw [ha, hS] at e
      exact ⟨_, e⟩
  · intro h
    cases h with
    | intro X hX =>
      refine ⟨fun z => X (a.fD z), ?_⟩
      apply (a.pG w0 _ _).mpr
      rw [ha, hS]
      have e : (fun z => X (a.fD (a.gD z))) = X := funext fun z => by rw [a.rD]
      rw [e]; exact hX

-- Todo predicado definible es invariante (sin elección).
theorem dfml_invariant (M : Model) (w0 : M.W) : ∀ φ : DFml, InvD M w0 (φ.eval M w0)
  | .cont => cont_inv M w0
  | .nec => nec_inv M w0
  | .grounded => grounded_inv M w0
  | .neg φ => fun a ha x => not_congr (dfml_invariant M w0 φ a ha x)
  | .conj φ ψ => fun a ha x => and_congr (dfml_invariant M w0 φ a ha x) (dfml_invariant M w0 ψ a ha x)

-- Corolario: ningún predicado definible distingue elementos de la misma órbita.
theorem definable_no_distinguish (M : Model) (w0 : M.W) (φ : DFml) (a : Aut M)
    (ha : a.fW w0 = w0) (x : M.D) : φ.eval M w0 x ↔ φ.eval M w0 (a.fD x) :=
  dfml_invariant M w0 φ a ha x

-- Exención individual: si algún automorfismo que fija w0 mueve st, el predicado
-- "ser st" es arbitrario (0 axiomas).
theorem exemption_arbitrary (M : Model) (w0 : M.W) (st : M.D) (a : Aut M) (ha : a.fW w0 = w0)
    (hm : a.fD st ≠ st) : ArbitraryD M w0 (fun x => x = st) :=
  fun hI => hm ((hI a ha st).mp rfl)

-- ---------- (i) Exención de st en LocalPSR: M3 con el intercambio a ↔ b ----------
def swW3 : W3 → W3 | .w0 => .w0 | .w1 => .w2 | .w2 => .w1
def swD3 : D3 → D3 | .u => .u | .a => .b | .b => .a

def autM3 : Aut M3 where
  fW := swW3
  gW := swW3
  fD := swD3
  gD := swD3
  lW := fun w => by cases w <;> rfl
  rW := fun w => by cases w <;> rfl
  lD := fun x => by cases x <;> rfl
  rD := fun x => by cases x <;> rfl
  pR := fun _ _ => Iff.rfl
  pE := fun w x => by cases w <;> cases x <;> exact Iff.rfl
  pG := fun w X Y => by
    have hD : ∀ x, swD3 (swD3 x) = x := fun x => by cases x <;> rfl
    have hE : ∀ w y, E3 w y ↔ E3 (swW3 w) (swD3 y) := fun w y => by
      cases w <;> cases y <;> exact Iff.rfl
    have hU : ∀ y, swD3 y = .u ↔ y = .u := fun y => by cases y <;> simp [swD3]
    constructor
    · intro h
      refine ⟨fun x => ?_, ?_, fun y hy => ?_⟩
      · show X (swD3 x) ↔ x = D3.u
        exact (h.1 (swD3 x)).trans (hU x)
      · cases h.2.1 with | intro y hy => exact ⟨swD3 y, by show Y (swD3 (swD3 y)); rw [hD]; exact hy⟩
      · have := h.2.2 _ hy
        refine ⟨?_, fun e => this.2 ((hU _).mpr e)⟩
        have e2 := (hE w (swD3 y)).mp this.1; rw [hD] at e2; exact e2
    · intro h
      refine ⟨fun x => ?_, ?_, fun y hy => ?_⟩
      · have this : X (swD3 (swD3 x)) ↔ swD3 x = D3.u := h.1 (swD3 x)
        rw [hD] at this; exact this.trans (hU x)
      · cases h.2.1 with | intro y hy => exact ⟨_, hy⟩
      · have hy' : Y (swD3 (swD3 y)) := by rw [hD]; exact hy
        have := h.2.2 _ hy'
        refine ⟨(hE w y).mpr ?_, fun e => this.2 (by rw [e]; rfl)⟩
        cases w <;> exact this.1

theorem st_exemption_arbitrary :
    ArbitraryD M3 .w0 (fun x => x = .a) ∧ M3.Cont .w0 .a ∧ M3.Cont .w0 .b ∧
    (∀ φ : DFml, φ.eval M3 .w0 .a ↔ φ.eval M3 .w0 .b) :=
  ⟨exemption_arbitrary M3 .w0 .a autM3 rfl (fun h => D3.noConfusion h), m3_cont_a,
   ⟨trivial, .w1, trivial, fun h => h⟩,
   fun φ => definable_no_distinguish M3 .w0 φ autM3 rfl .a⟩

-- ---------- (ii) Dos necesarios intercambiables ----------
inductive D2Nec where | n1 | n2 | c

def E2Nec : W2 → D2Nec → Prop
  | _, .n1 => True
  | _, .n2 => True
  | .w0, .c => True
  | .w1, .c => False

def M2Nec : Model where
  W := W2
  R := fun _ _ => True
  D := D2Nec
  E := E2Nec
  G := fun w X Y => w = .w0 ∧ (∀ x, X x ↔ x = .n1 ∨ x = .n2) ∧ ∀ y, Y y ↔ y = .c

def sw2Nec : D2Nec → D2Nec | .n1 => .n2 | .n2 => .n1 | .c => .c

def autM2Nec : Aut M2Nec where
  fW := id
  gW := id
  fD := sw2Nec
  gD := sw2Nec
  lW := fun _ => rfl
  rW := fun _ => rfl
  lD := fun x => by cases x <;> rfl
  rD := fun x => by cases x <;> rfl
  pR := fun _ _ => Iff.rfl
  pE := fun w x => by cases w <;> cases x <;> exact Iff.rfl
  pG := fun w X Y => by
    have hD : ∀ x, sw2Nec (sw2Nec x) = x := fun x => by cases x <;> rfl
    have hN : ∀ x, (sw2Nec x = .n1 ∨ sw2Nec x = .n2) ↔ (x = .n1 ∨ x = .n2) := fun x => by
      cases x <;> simp [sw2Nec]
    have hC : ∀ x, sw2Nec x = .c ↔ x = .c := fun x => by cases x <;> simp [sw2Nec]
    constructor
    · intro h
      exact ⟨h.1, fun x => (h.2.1 _).trans (hN x), fun y => (h.2.2 _).trans (hC y)⟩
    · intro h
      refine ⟨h.1, fun x => ?_, fun y => ?_⟩
      · have this : X (sw2Nec (sw2Nec x)) ↔ (sw2Nec x = .n1 ∨ sw2Nec x = .n2) := h.2.1 (sw2Nec x)
        rw [hD] at this; exact this.trans (hN _)
      · have this : Y (sw2Nec (sw2Nec y)) ↔ sw2Nec y = .c := h.2.2 (sw2Nec y)
        rw [hD] at this; exact this.trans (hC _)

theorem m2nec_not_zab : ¬ ZeroArbitraryBoundary M2Nec .w0 := by
  intro hZ
  have hn1 : M2Nec.NecExConstructive .w0 .n1 := ⟨trivial, fun v _ h => h (by cases v <;> exact trivial)⟩
  have hn2 : M2Nec.NecExConstructive .w0 .n2 := ⟨trivial, fun v _ h => h (by cases v <;> exact trivial)⟩
  have hG : M2Nec.G .w0 (fun x => x = .n1 ∨ x = .n2) (fun y => y = .c) :=
    ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  have := ((hZ .n1 .n2 hn1 hn2 0 .w0 rfl).2 (fun y => y = .c) ⟨.c, rfl⟩
    (fun y hy => by rw [hy]; exact ⟨trivial, .w1, trivial, fun h => h⟩)).2 _ hG .n2
  cases this.mp (Or.inr rfl)

theorem two_necessaries_arbitrary :
    M2Nec.NecEx .w0 .n1 ∧ M2Nec.NecEx .w0 .n2 ∧ ArbitraryD M2Nec .w0 (fun x => x = .n1) ∧
    ¬ ZeroArbitraryBoundary M2Nec .w0 :=
  ⟨⟨trivial, fun v _ => by cases v <;> exact trivial⟩, ⟨trivial, fun v _ => by cases v <;> exact trivial⟩,
   exemption_arbitrary M2Nec .w0 .n1 autM2Nec rfl (fun h => D2Nec.noConfusion h), m2nec_not_zab⟩

-- ---------- (iii) McEar: fundamentación sólo en w0 ----------
-- Base simétrica: el fundamento opera en ambos mundos; w0 ↔ w1 con a ↔ b.
def ESym : W2 → D3 → Prop
  | _, .u => True
  | .w0, .a => True
  | .w1, .a => False
  | .w0, .b => False
  | .w1, .b => True

def MSymW : Model where
  W := W2
  R := fun _ _ => True
  D := D3
  E := ESym
  G := fun w X Y => (∀ x, X x ↔ x = .u) ∧ (∃ y, Y y) ∧ ∀ y, Y y → ESym w y ∧ y ≠ .u

-- McEar = la base restringida a w0.
def MMcSym : Model where
  W := W2
  R := fun _ _ => True
  D := D3
  E := ESym
  G := fun w X Y => w = .w0 ∧ MSymW.G w X Y

def swW2 : W2 → W2 | .w0 => .w1 | .w1 => .w0

def autMSymW : Aut MSymW where
  fW := swW2
  gW := swW2
  fD := swD3
  gD := swD3
  lW := fun w => by cases w <;> rfl
  rW := fun w => by cases w <;> rfl
  lD := fun x => by cases x <;> rfl
  rD := fun x => by cases x <;> rfl
  pR := fun _ _ => Iff.rfl
  pE := fun w x => by cases w <;> cases x <;> exact Iff.rfl
  pG := fun w X Y => by
    have hD : ∀ x, swD3 (swD3 x) = x := fun x => by cases x <;> rfl
    have hE : ∀ w y, ESym w y ↔ ESym (swW2 w) (swD3 y) := fun w y => by
      cases w <;> cases y <;> exact Iff.rfl
    have hU : ∀ y, swD3 y = .u ↔ y = .u := fun y => by cases y <;> simp [swD3]
    constructor
    · intro h
      refine ⟨fun x => ?_, ?_, fun y hy => ?_⟩
      · show X (swD3 x) ↔ x = D3.u
        exact (h.1 (swD3 x)).trans (hU x)
      · cases h.2.1 with | intro y hy => exact ⟨swD3 y, by show Y (swD3 (swD3 y)); rw [hD]; exact hy⟩
      · have := h.2.2 _ hy
        refine ⟨?_, fun e => this.2 ((hU _).mpr e)⟩
        have e2 := (hE w (swD3 y)).mp this.1; rw [hD] at e2; exact e2
    · intro h
      refine ⟨fun x => ?_, ?_, fun y hy => ?_⟩
      · have this : X (swD3 (swD3 x)) ↔ swD3 x = D3.u := h.1 (swD3 x)
        rw [hD] at this; exact this.trans (hU x)
      · cases h.2.1 with | intro y hy => exact ⟨_, hy⟩
      · have hy' : Y (swD3 (swD3 y)) := by rw [hD]; exact hy
        have := h.2.2 _ hy'
        refine ⟨(hE w y).mpr this.1, fun e => this.2 (by rw [e]; rfl)⟩

theorem mcear_boundary_arbitrary : ArbitraryW MSymW (fun w => w = .w0) := fun hI =>
  W2.noConfusion ((hI autMSymW .w0).mp rfl)

-- RIGIDEZ (honestidad): dentro del propio modelo McEar todo automorfismo fija w0,
-- así que la frontera "w = w0" es invariante ALLÍ trivialmente. La invariancia sólo
-- detecta la arbitrariedad respecto de la base simétrica, no dentro del modelo rígido.
theorem mcear_rigid (a : Aut MMcSym) : a.fW .w0 = .w0 := by
  have hG : MMcSym.G .w0 (fun x => x = .u) (fun y => y = .a) :=
    ⟨rfl, fun _ => Iff.rfl, ⟨.a, rfl⟩, fun y hy => by rw [hy]; exact ⟨trivial, fun h => D3.noConfusion h⟩⟩
  exact ((a.pG .w0 _ _).mp hG).1

theorem mcear_boundary_invariant_in_rigid : InvW MMcSym (fun w => w = .w0) := by
  intro a w
  constructor
  · intro e; rw [e]; exact mcear_rigid a
  · intro e
    have := congrArg a.gW (e.trans (mcear_rigid a).symm)
    exact (a.lW w).symm.trans (this.trans (a.lW _))

-- ---------- (iv) Demiurgo con tope N: el tope no es invariante ----------
def MDemiBase : Model where
  W := Nat
  R := fun _ _ => True
  D := Option Nat
  E := EDemi
  G := fun w X Y => (∀ x, X x ↔ x = none) ∧ (∃ y, Y y) ∧ ∀ y, Y y → y = some w

-- El Demiurgo es la base recortada al conjunto de mundos {w ≤ N} (definicional).
theorem demi_is_cap_restriction (N w : Nat) (X Y : Option Nat → Prop) :
    (MDemi N).G w X Y ↔ (w ≤ N ∧ MDemiBase.G w X Y) := Iff.rfl

def swN (N k : Nat) : Nat := if k = N then N + 1 else if k = N + 1 then N else k

theorem swN_inv (N k : Nat) : swN N (swN N k) = k := by
  unfold swN
  cases Nat.decEq k N with
  | isTrue h1 => subst h1; rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_self k), ite_eq_left rfl]
  | isFalse h1 =>
    cases Nat.decEq k (N + 1) with
    | isTrue h2 => subst h2; rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl]
    | isFalse h2 => rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

def swO (N : Nat) : Option Nat → Option Nat
  | none => none
  | some k => some (swN N k)

theorem swO_inv (N : Nat) (x : Option Nat) : swO N (swO N x) = x := by
  cases x with
  | none => rfl
  | some k => show some (swN N (swN N k)) = some k; rw [swN_inv]

theorem swN_inj (N a b : Nat) (h : swN N a = swN N b) : a = b := by
  have := congrArg (swN N) h; rw [swN_inv, swN_inv] at this; exact this

def autDemi (N : Nat) : Aut MDemiBase where
  fW := swN N
  gW := swN N
  fD := swO N
  gD := swO N
  lW := swN_inv N
  rW := swN_inv N
  lD := swO_inv N
  rD := swO_inv N
  pR := fun _ _ => Iff.rfl
  pE := fun w x => by
    cases x with
    | none => exact Iff.rfl
    | some k =>
      show k = w ↔ swN N k = swN N w
      exact ⟨fun e => by rw [e], swN_inj N k w⟩
  pG := fun w X Y => by
    have hN : ∀ x, swO N x = none ↔ x = none := fun x => by
      cases x with
      | none => exact Iff.rfl
      | some k => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    constructor
    · intro h
      refine ⟨fun x => (h.1 (swO N x)).trans (hN x), ?_, fun y hy => ?_⟩
      · cases h.2.1 with | intro y hy => exact ⟨swO N y, by show Y (swO N (swO N y)); rw [swO_inv]; exact hy⟩
      · have e := h.2.2 _ hy
        have := congrArg (swO N) e; rw [swO_inv] at this; exact this
    · intro h
      refine ⟨fun x => ?_, ?_, fun y hy => ?_⟩
      · have this : X (swO N (swO N x)) ↔ swO N x = none := h.1 (swO N x)
        rw [swO_inv] at this; exact this.trans (hN x)
      · cases h.2.1 with | intro y hy => exact ⟨_, hy⟩
      · have hy' : Y (swO N (swO N y)) := by rw [swO_inv]; exact hy
        have e := h.2.2 _ hy'
        have := congrArg (swO N) e; rw [swO_inv] at this; rw [this]
        exact congrArg some (swN_inv N w)

theorem demiurge_cap_arbitrary (N : Nat) : ArbitraryW MDemiBase (fun (w : Nat) => w ≤ N) := fun hI => by
  have h := (hI (autDemi N) N).mp (Nat.le_refl N)
  have e : swN N N = N + 1 := by unfold swN; exact ite_eq_left rfl
  have h' : swN N N ≤ N := h
  rw [e] at h'
  exact Nat.not_succ_le_self N h'

-- ---------- (v) Modelo rígido: invariancia trivial (honestidad) ----------
def MRig : Model where
  W := Unit
  R := fun _ _ => True
  D := Bool
  E := fun _ b => b = true
  G := fun _ _ _ => False

theorem mrig_fixes (a : Aut MRig) (x : Bool) : a.fD x = x := by
  have ht : a.fD true = true := (a.pE () true).mp rfl
  cases x with
  | true => exact ht
  | false =>
    cases hf : a.fD false with
    | false => rfl
    | true =>
      have := congrArg a.gD (hf.trans ht.symm)
      have e := (a.lD false).symm.trans (this.trans (a.lD true))
      cases e

-- En un modelo rígido TODO predicado es invariante, incluso uno que "elige" un
-- individuo: la invariancia por Aut no detecta nada allí.
theorem rigid_all_invariant (P : Bool → Prop) : InvD MRig () P := fun a _ x => by
  rw [mrig_fixes a x]

-- ---------- Relación con ZAB y PluralZAB ----------
-- (a) La exigencia finita de Carroll es invariante bajo TODA biyección de Nat (y
-- por tanto bajo todo automorfismo): el corte finito/totalidad es ESTRUCTURAL.
theorem reqFin_bij_invariant (f g : Nat → Nat) (hl : ∀ x, g (f x) = x) (hr : ∀ x, f (g x) = x)
    (Y : Nat → Prop) : ReqFin Y ↔ ReqFin (fun z => Y (g z)) := by
  constructor
  · intro h
    cases h.1 with
    | intro y hy =>
      cases h.2 with
      | intro l hl' =>
        refine ⟨⟨f y, by show Y (g (f y)); rw [hl]; exact hy⟩, l.map f, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
        · exact List.mem_map.mpr ⟨g z, (hl' _).mp hz, hr z⟩
        · cases List.mem_map.mp hz with
          | intro a ha => show Y (g z); rw [← ha.2, hl]; exact (hl' a).mpr ha.1
  · intro h
    cases h.1 with
    | intro y hy =>
      cases h.2 with
      | intro l hl' =>
        refine ⟨⟨g y, hy⟩, l.map g, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
        · have : (fun z => Y (g z)) (f z) := by show Y (g (f z)); rw [hl]; exact hz
          exact List.mem_map.mpr ⟨f z, (hl' _).mp this, hl z⟩
        · cases List.mem_map.mp hz with
          | intro a ha => rw [← ha.2]; exact (hl' a).mpr ha.1

theorem carroll_reqFin_invariant : InvPl M_Carroll_Local .w0 ReqFin :=
  fun a _ Y => reqFin_bij_invariant a.fD a.gD a.lD a.rD Y

-- HONESTIDAD: la invariancia por Aut NO implica ZAB-pluralidades. El corte de
-- Carroll (finito/totalidad) es invariante y aun así viola PluralZAB.
theorem invariance_not_pluralZAB :
    InvPl M_Carroll_Local .w0 ReqFin ∧ ¬ PluralZAB M_Carroll_Local .w0 ReqFin :=
  ⟨carroll_reqFin_invariant, carroll_escape_not_pluralZAB⟩

-- (b) La EXENCIÓN INDIVIDUAL (segundo cuerno de la tenaza) sí rompe ambas cosas:
-- viola PluralZAB siempre que haya otro contingente (0 axiomas)...
def ReqExempt (M : Model) (st : M.D) : (M.D → Prop) → Prop := fun Y => ¬ Y st

theorem exemption_violates_pluralZAB (M : Model) (w0 : M.W) (st y : M.D)
    (hst : M.Cont w0 st) (hy : M.Cont w0 y) (hne : y ≠ st) :
    ¬ PluralZAB M w0 (ReqExempt M st) := fun hZ =>
  ((hZ (fun z => z = y) (fun z => z = y ∨ z = st) ⟨⟨y, rfl⟩, fun z e => by rw [e]; exact hy⟩
    ⟨⟨y, Or.inl rfl⟩, fun z h => match h with | Or.inl e => by rw [e]; exact hy | Or.inr e => by rw [e]; exact hst⟩
    (fun _ h => Or.inl h)).mp (fun e => hne e.symm)) (Or.inr rfl)

-- ...y es arbitraria por Aut cuando un automorfismo mueve st (M3: st = a).
theorem exemption_double_break :
    ¬ PluralZAB M3 .w0 (ReqExempt M3 .a) ∧ ArbitraryD M3 .w0 (fun x => x = .a) :=
  ⟨exemption_violates_pluralZAB M3 .w0 .a .b m3_cont_a ⟨trivial, .w1, trivial, fun h => h⟩
    (fun h => D3.noConfusion h), st_exemption_arbitrary.1⟩

-- Resumen de la clasificación (conjunción de enunciados).
theorem erlangen_sheet :
    type_of% dfml_invariant ∧ type_of% st_exemption_arbitrary ∧
    type_of% two_necessaries_arbitrary ∧ type_of% mcear_boundary_arbitrary ∧
    type_of% mcear_boundary_invariant_in_rigid ∧ type_of% demiurge_cap_arbitrary ∧
    type_of% rigid_all_invariant ∧ type_of% invariance_not_pluralZAB ∧
    type_of% exemption_double_break :=
  ⟨dfml_invariant, st_exemption_arbitrary, two_necessaries_arbitrary, mcear_boundary_arbitrary,
   mcear_boundary_invariant_in_rigid, demiurge_cap_arbitrary, rigid_all_invariant,
   invariance_not_pluralZAB, exemption_double_break⟩

-- ============================================================
-- 112. ABISMO 1 CONTRA EL EXTERNISMO: Safety modal sobre (W, R, w0)
-- ============================================================
-- Creencia "o existe" formada a partir del dato d: SEGURA si en todo mundo
-- accesible cercano donde se da el dato (misma formación), o existe.
def SafeBelief (M : Model) (w0 : M.W) (Close : M.W → Prop) (d o : M.D) : Prop :=
  ∀ v, M.R w0 v → Close v → M.E v d → M.E v o

-- Brutalidad cercana: en algún mundo cercano existe algo sin fundamento.
def CloseBrute (M : Model) (w0 : M.W) (Close : M.W → Prop) : Prop :=
  ∃ v y, M.R w0 v ∧ Close v ∧ M.E v y ∧ ¬ ∃ X, M.G v X (fun z => z = y)

-- Paridad modal de la brutalidad (NEGABLE; simetría de Koons–Pruss §4): si lo bruto
-- es cercano, cualquier dato contingente puede darse cerca sin cualquier objeto.
def ModalBruteParity (M : Model) (w0 : M.W) (Close : M.W → Prop) : Prop :=
  CloseBrute M w0 Close → ∀ d o, M.Cont w0 d → M.Cont w0 o → d ≠ o →
    ∃ v, M.R w0 v ∧ Close v ∧ M.E v d ∧ ¬ M.E v o

-- Restricción modal explicativa (un PSR local disfrazado): en todo mundo cercano
-- donde está el dato, el dato está fundado y el objeto está entre sus fundamentos.
def ExplRestr (M : Model) (w0 : M.W) (Close : M.W → Prop) (d o : M.D) : Prop :=
  ∀ v, M.R w0 v → Close v → M.E v d → ∃ X, M.G v X (fun z => z = d) ∧ X o

-- COLAPSO EXTERNISTA (0 axiomas): con paridad modal y brutalidad cercana, ninguna
-- creencia sobre un contingente distinto del dato es segura.
theorem externist_collapse (M : Model) (w0 : M.W) (Close : M.W → Prop)
    (hPar : ModalBruteParity M w0 Close) (hB : CloseBrute M w0 Close) :
    ∀ d o, M.Cont w0 d → M.Cont w0 o → d ≠ o → ¬ SafeBelief M w0 Close d o :=
  fun d o hd ho hne hS => match hPar hB d o hd ho hne with
    | ⟨v, hR, hC, hE, hN⟩ => hN (hS v hR hC hE)

-- Con la restricción explicativa y A3, la creencia es segura (0 axiomas).
theorem safe_of_restriction (M : Model) (w0 : M.W) (Close : M.W → Prop) (d o : M.D)
    (h3 : M.AxA3) (hR : ExplRestr M w0 Close d o) : SafeBelief M w0 Close d o :=
  fun v hv hC hE => match hR v hv hC hE with
    | ⟨X, hX, ho⟩ => (h3 v X _ hX).2.1 o ho

-- Precio (0 axiomas): mantener Safety con brutalidad cercana exige negar la paridad
-- modal, y la restricción explicativa la niega.
theorem restriction_breaks_parity (M : Model) (w0 : M.W) (Close : M.W → Prop) (d o : M.D)
    (h3 : M.AxA3) (hB : CloseBrute M w0 Close) (hR : ExplRestr M w0 Close d o)
    (hd : M.Cont w0 d) (ho : M.Cont w0 o) (hne : d ≠ o) : ¬ ModalBruteParity M w0 Close :=
  fun hPar => externist_collapse M w0 Close hPar hB d o hd ho hne (safe_of_restriction M w0 Close d o h3 hR)

-- Mutante honesto: brutalidad cercana REAL (z sin fundamento en w1), creencia segura,
-- paridad modal falsa; el precio es la restricción explicativa sobre (d, o).
def ESafe : W2 → D3 → Prop
  | .w0, _ => True
  | .w1, .u => True
  | .w1, .a => False
  | .w1, .b => False

def MSafe : Model where
  W := W2
  R := fun _ _ => True
  D := D3
  E := ESafe
  G := fun w X Y => w = .w0 ∧ (∀ x, X x ↔ x = .b) ∧ ∀ y, Y y ↔ y = .a

theorem externist_mutant :
    CloseBrute MSafe .w0 (fun _ => True) ∧ SafeBelief MSafe .w0 (fun _ => True) .a .b ∧
    ExplRestr MSafe .w0 (fun _ => True) .a .b ∧ ¬ ModalBruteParity MSafe .w0 (fun _ => True) := by
  have h3 : MSafe.AxA3 := by
    intro w X Y hG
    rcases hG with ⟨hw, hX, hY⟩
    subst hw
    refine ⟨⟨.b, (hX .b).mpr rfl⟩, fun _ _ => trivial, fun _ _ => trivial, fun x hx hy => ?_⟩
    have e1 := (hX x).mp hx; have e2 := (hY x).mp hy; rw [e1] at e2; cases e2
  have hR : ExplRestr MSafe .w0 (fun _ => True) .a .b := by
    intro v _ _ hE
    cases v with
    | w0 => exact ⟨fun x => x = .b, ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩, rfl⟩
    | w1 => exact hE.elim
  have hB : CloseBrute MSafe .w0 (fun _ => True) :=
    ⟨.w1, .u, trivial, trivial, trivial, fun ⟨X, hX⟩ => W2.noConfusion hX.1⟩
  exact ⟨hB, safe_of_restriction _ _ _ _ _ h3 hR, hR,
    restriction_breaks_parity _ _ _ _ _ h3 hB hR ⟨trivial, .w1, trivial, fun h => h⟩
      ⟨trivial, .w1, trivial, fun h => h⟩ (fun h => D3.noConfusion h)⟩

-- ============================================================
-- 113. LAW CON BIENES GRATUITOS Y DEPENDENCIA ASIMÉTRICA (Nat × Nat, 0 axiomas)
-- ============================================================
-- Estado del mundo = (g, s): unidades de bien y de sufrimiento. `Feas g s`: factible.
-- Dependencia asimétrica (NEGABLE): el mal parasita un bien previo (s ≤ g) y el
-- bien es posible sin mal (Feas g 0).
def AsymDep (Feas : Nat → Nat → Prop) : Prop := (∀ g s, Feas g s → s ≤ g) ∧ ∀ g, Feas g 0

-- Preferencias: el malvado valora s − g; el bueno g − s (comparaciones sin restas).
def EvilPrefers (g s g' s' : Nat) : Prop := s + g' > s' + g
def GoodPrefers (g s g' s' : Nat) : Prop := g + s' > g' + s

-- No al revés: no hay mal sin bien.
theorem no_evil_without_good (Feas : Nat → Nat → Prop) (h : AsymDep Feas) (s : Nat) (hs : 0 < s) :
    ¬ Feas 0 s := fun hF => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hs (h.1 0 s hF))

-- El malvado prefiere estrictamente NO añadir un bien gratuito (sin sufrimiento
-- compensatorio): no tiene razón para él.
theorem evil_no_reason_gratuitous_good (g s k : Nat) (hk : 0 < k) :
    EvilPrefers g s (g + k) s ∧ ¬ EvilPrefers (g + k) s g s := by
  refine ⟨?_, fun h => ?_⟩
  · show s + (g + k) > s + g
    exact Nat.add_lt_add_left (Nat.lt_add_of_pos_right hk) s
  · have h' : s + g > s + (g + k) := h
    exact Nat.lt_irrefl _ (Nat.lt_trans h' (Nat.add_lt_add_left (Nat.lt_add_of_pos_right hk) s))

-- Todo estado factible con bien excedente (g > s) es subóptimo para el malvado: el
-- estado (s, s) es factible si (s, s) lo es, y él lo prefiere estrictamente.
theorem evil_surplus_suboptimal (g s : Nat) (h : s < g) : EvilPrefers s s g s := by
  show s + g > s + s
  exact Nat.add_lt_add_left h s

-- ASIMETRÍA de valor alcanzable: con dependencia asimétrica el valor neto del
-- malvado está acotado por 0 (s ≤ g), mientras que el del bueno no está acotado.
theorem law_asymmetry (Feas : Nat → Nat → Prop) (h : AsymDep Feas) :
    (∀ g s, Feas g s → s ≤ g) ∧ (∀ n, ∃ g s, Feas g s ∧ s + n ≤ g) ∧
    ¬ (∀ n, ∃ g s, Feas g s ∧ g + n ≤ s) :=
  ⟨h.1, fun n => ⟨n, 0, h.2 n, by rw [Nat.zero_add]; exact Nat.le_refl n⟩, fun hU =>
    match hU 1 with
    | ⟨g, s, hF, hle⟩ => Nat.not_succ_le_self g (Nat.le_trans hle (h.1 g s hF))⟩

-- Mutante: sin dependencia asimétrica (todo factible) vuelve la simetría de Law:
-- el valor del malvado tampoco está acotado.
theorem law_mut_no_asym :
    ¬ AsymDep (fun _ _ => True) ∧ (∀ n, ∃ g s, (fun _ _ => True : Nat → Nat → Prop) g s ∧ g + n ≤ s) :=
  ⟨fun h => Nat.not_succ_le_self 0 (h.1 0 1 trivial),
   fun n => ⟨0, n, trivial, by rw [Nat.zero_add]; exact Nat.le_refl n⟩⟩

-- ============================================================
-- 114. TESTIGO INFINITO SIN DEMIURGO FINITO: P11 en el teorema maestro
-- ============================================================
theorem noCap_of_fg (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (Ch Ag : (M.D → Prop) → Prop)
    (u : M.D) (hfg : FirstGround M w0 ST Ch Ag u) (hL : LimitRequiresExternalDep M w0) :
    NoCap M w0 u :=
  match hfg.2.2.2.2.2.2.2.2.2 with
  | ⟨X, hIP, hX, _⟩ =>
    noCap_of_aseity M w0 u hL hfg.1.1 ⟨X, M.Cont w0, hIP.1, (hX u).mpr rfl⟩ hfg.2.2.2.1

def Profile314 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D) : Prop :=
  Profile311 M w0 ST Chancy Agential K Bad Wills u ∧ NoCap M w0 u

-- Premisas v3.11 + P11 ⇒ perfil único SIN TOPE (sin elección).
theorem supreme314_theorem (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (P : Premises311 M w0 ST st Chancy Agential K Good Bad Wills)
    (hL : LimitRequiresExternalDep M w0) :
    ∃ u, Profile314 M w0 ST Chancy Agential K Bad Wills u ∧
      ∀ v, Profile314 M w0 ST Chancy Agential K Bad Wills v → v = u :=
  match supreme311_theorem M w0 ST st Chancy Agential K Good Bad Wills P with
  | ⟨u, hu, huniq⟩ => ⟨u, ⟨hu, noCap_of_fg M w0 ST Chancy Agential u hu.1 hL⟩,
      fun v hv => huniq v hv.1⟩

-- Valores no triviales en mundos Nat.
def GoodI : (Nat → Prop) → Prop := fun g => (∀ w, g w) ∨ (∀ w, g w ↔ w ≠ 1)
def BadI : (Nat → Prop) → Prop := fun p => ∀ w, p w ↔ w = 1
def WillsTopI : Nat → Option Nat → (Nat → Prop) → Prop := fun _ _ p => ∀ w, p w

theorem goodI_0 (g : Nat → Prop) (h : GoodI g) : g 0 := by
  cases h with
  | inl h => exact h 0
  | inr h => exact (h 0).mpr (fun e => Nat.zero_ne_one e)

theorem privative_I : PrivativeTheory GoodI BadI := by
  refine ⟨fun p hp => ⟨fun w => w ≠ 1, Or.inr fun _ => Iff.rfl, fun w => ?_⟩,
    Or.inl fun _ => trivial, fun p hp => ⟨1, (hp 1).mpr rfl⟩⟩
  rw [hp w]
  exact ⟨fun e hne => hne e, fun h => Decidable.byContradiction fun hn => h hn⟩

theorem endsI_top : EndsPositive MInfGround (0 : Nat) GoodI WillsTopI := fun _ _ hp =>
  Or.inl fun hpr => match hpr with
    | ⟨g, hg, he⟩ => (he (0 : Nat)).mp (hp (0 : Nat)) (goodI_0 g hg)

theorem inf_necC_none (x : Option Nat) (h : MInfGround.NecExConstructive (0 : Nat) x) : x = none := by
  cases x with
  | none => rfl
  | some k => exact (h.2 k trivial (fun hk => hk rfl)).elim

theorem inf_zab : ZeroArbitraryBoundary MInfGround (0 : Nat) := by
  intro x y hx hy _ v _
  rw [inf_necC_none x hx, inf_necC_none y hy]
  exact ⟨trivial, fun Y hNE hAll => ⟨inf_A2 v Y hNE hAll, fun X hX z => hX.1 z⟩⟩

theorem inf_wf : WellFounded (inducedSG MInfGround (0 : Nat)) := by
  have accN : Acc (inducedSG MInfGround (0 : Nat)) none := Acc.intro _ fun x hx => by
    rcases hx with ⟨X, Y, hG, _, hY⟩
    exact ((hG.2.2 none hY).2 rfl).elim
  exact ⟨fun y => Acc.intro y fun x hx => by
    rcases hx with ⟨X, Y, hG, hX, _⟩
    rw [(hG.1 x).mp hX]; exact accN⟩

theorem inf_indPSR : IndPSR MInfGround (0 : Nat) := fun y hy =>
  ⟨none, ⟨fun x => x = none, fun z => z = y,
    ⟨fun _ => Iff.rfl, ⟨y, rfl⟩, fun z hz => by rw [hz]; exact (inf_cont_iff 0 y).mp hy⟩, rfl, rfl⟩,
   trivial⟩

-- CONSISTENCIA en el modelo INFINITO: premisas v3.11 (valores no triviales) + P11,
-- con perfil sin tope; además la tenaza (WF + PSR individual) vale allí.
theorem supreme314_consistent :
    Premises311 MInfGround (0 : Nat) ST_i (some 1) ChInf AgInf (KTruth MInfGround) GoodI BadI WillsTopI ∧
    LimitRequiresExternalDep MInfGround (0 : Nat) ∧ (∃ p, BadI p) ∧
    (∃ z, Profile314 MInfGround (0 : Nat) ST_i ChInf AgInf (KTruth MInfGround) BadI WillsTopI z) ∧
    WellFounded (inducedSG MInfGround (0 : Nat)) ∧ IndPSR MInfGround (0 : Nat) := by
  have P : Premises311 MInfGround (0 : Nat) ST_i (some 1) ChInf AgInf (KTruth MInfGround)
      GoodI BadI WillsTopI :=
    ⟨inf_primitives.p1, inf_primitives.p2, inf_primitives.p3, inf_primitives.p4, inf_primitives.p8,
     inf_primitives.p9, inf_zab, pk2_truth _ _ _, privative_I, endsI_top⟩
  refine ⟨P, inf_P11, ⟨_, fun _ => Iff.rfl⟩, ?_, inf_wf, inf_indPSR⟩
  cases supreme314_theorem _ _ _ _ _ _ _ _ _ _ P inf_P11 with
  | intro z hz => exact ⟨z, hz.1⟩

-- El Demiurgo finito (M3, tope 2) queda EXCLUIDO por P11.
theorem supreme314_excludes_finite_demiurge :
    PowerCap M3 .w0 .u 2 ∧ ¬ LimitRequiresExternalDep M3 .w0 ∧
    ¬ ∃ z, Profile314 M3 .w0 ST_a ChM3 AgM3 (KTruth M3) BadP WillsTop z := by
  refine ⟨m3_powerCap2, fg_mut_P11.2.2.1, fun ⟨z, hz⟩ => ?_⟩
  have e : z = .u := e3_only_u z (fun v => hz.1.1.1.2 v trivial)
  rw [e] at hz
  exact hz.2 2 m3_powerCap2

-- ============================================================
-- 115. TEOREMA DEL ABISMO v3.14: P11 (sin Demiurgo finito) y la tenaza en la rama
--      del hecho bruto
-- ============================================================
theorem abyss_theorem_v314 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (Req : (M.D → Prop) → Prop) (Evid : M.D → Prop)
    (hPZ : PluralZAB M w0 Req) (hVer : Veridical M w0 Req) :
    (∃ u, Profile314 M w0 ST Chancy Agential K Bad Wills u ∧
        ∀ v, Profile314 M w0 ST Chancy Agential K Bad Wills v → v = u) ∨
    (¬ M.AxA2 w0 ∧ (∀ b, M.Cont w0 b → ¬ Warranted M w0 Req Evid b) ∧
        (PluralZABG M w0 → ∀ Y, ContPlural M w0 Y → ¬ ∃ X, M.G w0 X Y) ∧
        (WellFounded (inducedSG M w0) → STCont M w0 ST → ST w0 st → ¬ LocalPSR M w0 ST)) ∨
    ¬ LimitRequiresExternalDep M w0 ∨
    ¬ M.AxA3 ∨
    ¬ STPrem M w0 ST st ∨
    ¬ GDG M w0 ∨
    ¬ ChanceNeedsST M w0 ST Chancy ∨
    ¬ ZeroArbitraryBoundary M w0 ∨
    (¬ Dichotomy M w0 Chancy Agential ∧
        ∃ u, FirstGround M w0 ST Chancy (fun _ => True) u ∧
          ∀ v, FirstGround M w0 ST Chancy (fun _ => True) v → v = u) ∨
    ¬ PracticalKnowledge2 M w0 K Agential ∨
    (¬ PrivativeTheory Good Bad ∧
        (EvilArgDiscriminates Good Bad w0 → ∀ g, Good g → ¬ g w0)) ∨
    ¬ EndsPositive M w0 Good Wills := by
  cases Classical.em (LimitRequiresExternalDep M w0) with
  | inr h => exact Or.inr (Or.inr (Or.inl h))
  | inl hL =>
  match abyss_theorem_v313 M w0 ST st Chancy Agential K Good Bad Wills Req Evid hPZ hVer with
  | Or.inl ⟨u, hu, huniq⟩ =>
      exact Or.inl ⟨u, ⟨hu, noCap_of_fg M w0 ST Chancy Agential u hu.1 hL⟩, fun v hv => huniq v hv.1⟩
  | Or.inr (Or.inl h) =>
      exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, fun hWF hSC hst hLoc =>
        tenaza_naturalist M w0 ST st hWF hLoc hSC hst⟩)
  | Or.inr (Or.inr h) => exact Or.inr (Or.inr (Or.inr h))

-- FICHA v3.14.
theorem abyss_sheet_v314 :
    type_of% abyss_sheet_v313 ∧
    -- Tenaza y los dos abismos de Carroll
    type_of% tenaza_constructive ∧ type_of% tenaza ∧ type_of% tenaza_naturalist ∧
    type_of% carroll_local_not_wellfounded ∧ type_of% carroll_two_abysses ∧
    type_of% carroll_violates_causal_patchwork ∧ type_of% carroll_regress_vs_recombination ∧
    -- Erlangen
    type_of% erlangen_sheet ∧
    -- Externismo
    type_of% externist_collapse ∧ type_of% restriction_breaks_parity ∧
    -- Law con dependencia asimétrica
    type_of% evil_no_reason_gratuitous_good ∧ type_of% law_asymmetry ∧
    -- Sin Demiurgo finito
    type_of% supreme314_theorem ∧ type_of% supreme314_excludes_finite_demiurge :=
  ⟨abyss_sheet_v313, tenaza_constructive, tenaza, tenaza_naturalist, carroll_local_not_wellfounded,
   carroll_two_abysses, carroll_violates_causal_patchwork, carroll_regress_vs_recombination,
   erlangen_sheet, externist_collapse, restriction_breaks_parity, evil_no_reason_gratuitous_good,
   law_asymmetry, supreme314_theorem, supreme314_excludes_finite_demiurge⟩

-- ============================================================
-- 116. CONSISTENCIA (modelo INFINITO) y MUTANTES de las premisas nuevas
-- ============================================================
theorem inf_cont_some1 : MInfGround.Cont (0 : Nat) (some 1) :=
  (inf_cont_iff 0 (some 1)).mpr ⟨fun h => Nat.one_ne_zero h, fun h => by cases h⟩

theorem abyss_consistent_v314 :
    Premises311 MInfGround (0 : Nat) ST_i (some 1) ChInf AgInf (KTruth MInfGround) GoodI BadI WillsTopI ∧
    LimitRequiresExternalDep MInfGround (0 : Nat) ∧
    PluralZAB MInfGround (0 : Nat) (fun _ => True) ∧ PluralZABG MInfGround (0 : Nat) ∧
    Veridical MInfGround (0 : Nat) (fun _ => True) ∧
    WellFounded (inducedSG MInfGround (0 : Nat)) ∧ IndPSR MInfGround (0 : Nat) ∧
    (∀ c, MInfGround.Cont (0 : Nat) c → Warranted MInfGround (0 : Nat) (fun _ => True) (fun _ => True) c) :=
  ⟨supreme314_consistent.1, inf_P11, fun _ _ _ _ _ => Iff.rfl, a2_pluralZABG _ _ (inf_A2 0),
   fun Y hNE hAll _ => inf_A2 0 Y hNE hAll, inf_wf, inf_indPSR,
   fun c hc => ⟨trivial, match inf_A2 0 (fun y => y = c) ⟨c, rfl⟩ (fun y e => by rw [e]; exact hc) with
     | ⟨X, hX⟩ => ⟨X, hX, fun _ _ => trivial⟩⟩⟩

-- Mutantes de las premisas nuevas (reunidos).
theorem abyss_mutants_v314 :
    type_of% tenaza_mut_WF ∧ type_of% tenaza_mut_LocalPSR ∧ type_of% externist_mutant ∧
    type_of% law_mut_no_asym ∧ type_of% fg_mut_P11 ∧ type_of% rigid_all_invariant :=
  ⟨tenaza_mut_WF, tenaza_mut_LocalPSR, externist_mutant, law_mut_no_asym, fg_mut_P11,
   rigid_all_invariant⟩

-- ============================================================
-- 117. TABLA `#print axioms` v3.14 (Lean 4.36.0, teoremas de §110–§116)
-- ============================================================
--   localPSR_gives_indPSR                    CONSTRUCTIVO (0 axiomas)
--   tenaza_constructive                      CONSTRUCTIVO (0 axiomas)
--   tenaza                                   CLÁSICO (propext, Classical.choice, Quot.sound)
--   tenaza_naturalist                        CONSTRUCTIVO (0 axiomas)
--   carroll_descending                       SIN ELECCIÓN (propext)
--   carroll_local_not_wellfounded            SIN ELECCIÓN (propext)
--   carroll_chain                            SIN ELECCIÓN (propext)
--   carroll_violates_causal_patchwork        SIN ELECCIÓN (propext)
--   carroll_regress_vs_recombination         SIN ELECCIÓN (propext)
--   patchwork_gives_wf                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   carroll_two_abysses                      CLÁSICO (propext, Classical.choice, Quot.sound)
--   tenaza_mut_WF                            SIN ELECCIÓN (propext)
--   tenaza_mut_LocalPSR                      CONSTRUCTIVO (0 axiomas)
--   tenaza_consistent                        CONSTRUCTIVO (0 axiomas)
--   inv_same_orbit                           CONSTRUCTIVO (0 axiomas)
--   cont_inv                                 CONSTRUCTIVO (0 axiomas)
--   nec_inv                                  CONSTRUCTIVO (0 axiomas)
--   grounded_inv                             SIN ELECCIÓN (propext, Quot.sound)
--   dfml_invariant                           SIN ELECCIÓN (propext, Quot.sound)
--   definable_no_distinguish                 SIN ELECCIÓN (propext, Quot.sound)
--   exemption_arbitrary                      CONSTRUCTIVO (0 axiomas)
--   st_exemption_arbitrary                   SIN ELECCIÓN (propext, Quot.sound)
--   m2nec_not_zab                            CONSTRUCTIVO (0 axiomas)
--   two_necessaries_arbitrary                SIN ELECCIÓN (propext)
--   mcear_boundary_arbitrary                 SIN ELECCIÓN (propext)
--   mcear_rigid                              CONSTRUCTIVO (0 axiomas)
--   mcear_boundary_invariant_in_rigid        CONSTRUCTIVO (0 axiomas)
--   demi_is_cap_restriction                  CONSTRUCTIVO (0 axiomas)
--   swN_inv                                  CONSTRUCTIVO (0 axiomas)
--   swO_inv                                  CONSTRUCTIVO (0 axiomas)
--   swN_inj                                  CONSTRUCTIVO (0 axiomas)
--   demiurge_cap_arbitrary                   CONSTRUCTIVO (0 axiomas)
--   mrig_fixes                               CONSTRUCTIVO (0 axiomas)
--   rigid_all_invariant                      CONSTRUCTIVO (0 axiomas)
--   reqFin_bij_invariant                     SIN ELECCIÓN (propext, Quot.sound)
--   carroll_reqFin_invariant                 SIN ELECCIÓN (propext, Quot.sound)
--   invariance_not_pluralZAB                 SIN ELECCIÓN (propext, Quot.sound)
--   exemption_violates_pluralZAB             CONSTRUCTIVO (0 axiomas)
--   exemption_double_break                   SIN ELECCIÓN (propext, Quot.sound)
--   erlangen_sheet                           SIN ELECCIÓN (propext, Quot.sound)
--   externist_collapse                       CONSTRUCTIVO (0 axiomas)
--   safe_of_restriction                      CONSTRUCTIVO (0 axiomas)
--   restriction_breaks_parity                CONSTRUCTIVO (0 axiomas)
--   externist_mutant                         CONSTRUCTIVO (0 axiomas)
--   no_evil_without_good                     CONSTRUCTIVO (0 axiomas)
--   evil_no_reason_gratuitous_good           CONSTRUCTIVO (0 axiomas)
--   evil_surplus_suboptimal                  CONSTRUCTIVO (0 axiomas)
--   law_asymmetry                            CONSTRUCTIVO (0 axiomas)
--   law_mut_no_asym                          CONSTRUCTIVO (0 axiomas)
--   noCap_of_fg                              CONSTRUCTIVO (0 axiomas)
--   supreme314_theorem                       SIN ELECCIÓN (propext, Quot.sound)
--   goodI_0                                  CONSTRUCTIVO (0 axiomas)
--   privative_I                              SIN ELECCIÓN (propext)
--   endsI_top                                CONSTRUCTIVO (0 axiomas)
--   inf_necC_none                            CONSTRUCTIVO (0 axiomas)
--   inf_zab                                  CONSTRUCTIVO (0 axiomas)
--   inf_wf                                   CONSTRUCTIVO (0 axiomas)
--   inf_indPSR                               CONSTRUCTIVO (0 axiomas)
--   supreme314_consistent                    SIN ELECCIÓN (propext, Quot.sound)
--   supreme314_excludes_finite_demiurge      SIN ELECCIÓN (propext)
--   abyss_theorem_v314                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_sheet_v314                         CLÁSICO (propext, Classical.choice, Quot.sound)
--   inf_cont_some1                           SIN ELECCIÓN (propext)
--   abyss_consistent_v314                    SIN ELECCIÓN (propext, Quot.sound)
--   abyss_mutants_v314                       SIN ELECCIÓN (propext)
-- Ningún axioma propio; ningún sorry.

-- ============================================================
-- 118. CORPUS CITADO (v3.15): tesis publicadas como estructuras de premisas
-- ============================================================
-- Convención. Cada campo lleva su cita (obra, año, página o §), VERIFICADA el
-- 2026-11-25 en una fuente abierta (indicada). "PUENTE" marca la traducción formal,
-- que es NUESTRA y no del autor: un autor puede rechazar el puente sin retractar
-- su texto. "Paráfrasis" marca lo que no es cita literal.
--
-- CARROLL, S. M. (2018) "Why Is There Something, Rather Than Nothing?",
-- arXiv:1802.02231v2 (paginación del PDF de arXiv).
structure CarrollCorpus (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop where
  -- p. 14: "the idea of a necessary being doesn't really hold together; there just
  -- isn't any such thing."  p. 16: "there are no necessary beings".
  noNecessary : ¬ ∃ x, M.NecEx w0 x
  -- p. 16: "Every attempt to answer the question ... ultimately grounds in a brute
  -- fact, a feature of reality that has no further explanation." PUENTE: alguna
  -- pluralidad contingente sin fundamento.
  someBrute : ∃ Y, ContPlural M w0 Y ∧ ¬ ∃ X, M.G w0 X Y
  -- p. 3: "Scientists are still happy, of course, to talk about explanations and
  -- reasons why ... when accounting for some particular state of affairs".
  -- PUENTE: LocalPSR (§89).
  localExpl : LocalPSR M w0 ST
  -- p. 14: "in contrast with the contingent nature of our universe".
  -- PUENTE: todo lo físico es contingente (STCont).
  physCont : STCont M w0 ST

-- Salida teísta del abismo (∃ perfil): retracta `noNecessary` (0 ax.).
theorem carroll_exit_theism_retracts (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D)
    (C : CarrollCorpus M w0 ST) (hu : Profile314 M w0 ST Chancy Agential K Bad Wills u) : False :=
  C.noNecessary ⟨u, hu.1.1.1⟩

-- Con WF, el corpus de Carroll es inconsistente con un solo físico (0 ax.): la
-- tenaza le obliga a retractar `localExpl` o `physCont`, o a negar WF.
theorem carroll_wf_retracts (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (C : CarrollCorpus M w0 ST) (hst : ST w0 st) (hWF : WellFounded (inducedSG M w0)) : False :=
  tenaza_naturalist M w0 ST st hWF C.localExpl C.physCont hst

-- HONESTIDAD: el corpus de Carroll es CONSISTENTE (M_Carroll_Local), al precio de ¬WF
-- (regreso actual infinito). Carroll no retracta nada de este artículo; paga ¬WF,
-- que no es tesis suya (y viola Patchwork causal: `carroll_two_abysses`).
theorem carroll_corpus_consistent :
    CarrollCorpus M_Carroll_Local .w0 ST_all ∧ ST_all .w0 (0 : Nat) ∧
    ¬ WellFounded (inducedSG M_Carroll_Local .w0) :=
  ⟨⟨carroll_local_consistent.2.2.2.2.1,
    ⟨M_Carroll_Local.Cont .w0, ⟨⟨(0 : Nat), carroll_all_cont 0⟩, fun _ h => h⟩, fun ⟨_, hG⟩ =>
      match hG.2 with
      | ⟨l, _, hl, _⟩ => Nat.not_succ_le_self (listSum l)
          (mem_le_listSum l (listSum l + 1) ((hl (listSum l + 1)).mp (carroll_all_cont _)))⟩,
    carroll_local_consistent.1.locPSR, fun y _ => carroll_all_cont y⟩,
   trivial, carroll_local_not_wellfounded⟩

-- ============================================================
-- 119. HUME (OJO: Hume NO fue ateo declarado; se le incluye como el escéptico
--      más influyente. Parte de los textos están en boca de Cleanthes.)
-- ============================================================
structure HumeCorpus (M : Model) (w0 : M.W) : Prop where
  -- Enquiry concerning Human Understanding (1748) XII, §12.28 (SBN 163–4), voz propia:
  -- "Whatever is may not be. No negation of a fact can involve a contradiction. The
  -- non-existence of any being, without exception, is as clear and distinct an idea
  -- as its existence."  Cf. Dialogues concerning Natural Religion (1779) IX, §9.5
  -- (KS 189), Cleanthes: "Whatever we conceive as existent, we can also conceive as
  -- non-existent. There is no being, therefore, whose non-existence implies a
  -- contradiction."  (davidhume.org)
  -- PUENTE: de "concebible / sin contradicción" a "no existe en un mundo accesible".
  mayNotBe : ∀ x, M.E w0 x → ∃ v, M.R w0 v ∧ ¬ M.E v x
  -- Carta a John Stewart (feb. 1754), Letters of David Hume (ed. Greig, 1932) i 186,
  -- citada por P. Millican, davidhume.org: "I never asserted so absurd a Proposition
  -- as that any thing might arise without a Cause".  (Sólo la niega como verdad de
  -- intuición o demostración; cf. Treatise 1.3.3.3: la separación es "possible for
  -- the imagination".) PUENTE: "surgir" ↦ ser contingente en w0; "causa" ↦ fundamento
  -- singular existente: PSR individual en el mundo actual (IndPSR, §110).
  causalMaxim : IndPSR M w0

-- TENAZA HUMEANA (0 ax.): sus dos tesis + WF + algo existente ⇒ ⊥. Ni siquiera hace
-- falta "físico": "whatever is may not be" vuelve contingente TODO lo existente.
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

-- Salida teísta: retracta "whatever is may not be" (0 ax.).
theorem hume_exit_theism_retracts (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D)
    (H : HumeCorpus M w0) (hu : Profile314 M w0 ST Chancy Agential K Bad Wills u) : False :=
  match H.mayNotBe u hu.1.1.1.1 with
  | ⟨v, hv, hn⟩ => hn (hu.1.1.1.2 v hv)

-- La salida de Hume es la de Cleanthes, Dialogues IX §9.8–9.9 (KS 190–1): "in tracing
-- an eternal succession of objects, it seems absurd to enquire for a general cause or
-- first author" ... "each part is caused by that which preceded it" ... "Did I show
-- you the particular causes of each individual in a collection of twenty particles
-- of matter, I should think it very unreasonable, should you afterwards ask me, what
-- was the cause of the whole twenty." = ¬WF y ¬A2. HONESTIDAD: el corpus es
-- CONSISTENTE con esa salida (M_Carroll_Local es una sucesión eterna); Hume no
-- retracta nada mientras acepte el regreso actual infinito.
theorem hume_corpus_consistent :
    HumeCorpus M_Carroll_Local .w0 ∧ ¬ WellFounded (inducedSG M_Carroll_Local .w0) ∧
    ¬ M_Carroll_Local.AxA2 .w0 :=
  ⟨⟨fun x _ => (carroll_all_cont x).2, fun y hy =>
      match carroll_local_consistent.1.locPSR y trivial hy with
      | ⟨X, hX, x, hx, _⟩ => ⟨x, ⟨X, _, hX, hx, rfl⟩, trivial⟩⟩,
   carroll_local_not_wellfounded, carroll_local_consistent.2.2.2.1⟩

-- ...pero el regreso choca con la separabilidad humeana, Treatise 1.1.7.3 (SBN 18):
-- "whatever objects are different are distinguishable, and ... whatever objects are
-- distinguishable are separable by the thought and imagination." PUENTE (nuestro,
-- discutible: Hume habla de ideas): separabilidad ↦ recombinación causal (Patchwork
-- causal, §35). Con ese puente Hume debe retractar UNA de tres tesis (clásico).
theorem hume_separability_retracts (M : Model) (w0 : M.W) (H : HumeCorpus M w0) (a : M.D)
    (ha : M.E w0 a) (r : M.D → M.D → Prop) (hP : CausalPatchwork r)
    (hSub : ∀ x y, inducedSG M w0 x y → r x y) : False :=
  hume_wf_retracts M w0 H a ha (patchwork_gives_wf M w0 r hP hSub)

-- ============================================================
-- 120. RUSSELL: debate BBC con Copleston (1948), "A Debate on the Argument from
--      Contingency", Third Programme; reimpreso en Why I Am Not a Christian (1957).
--      Texto verificado en ditext.com/russell/debate.html (sin paginación).
-- ============================================================
structure RussellCorpus (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Req : (M.D → Prop) → Prop) : Prop where
  -- "I shouldn't say unintelligible -- I think it is without explanation." /
  -- "what I'm saying is that the concept of cause is not applicable to the total." /
  -- "I should say that the universe is just there, and that's all."
  totalUngrounded : ¬ ∃ X, M.G w0 X (M.Cont w0)
  -- "I see no reason whatsoever to suppose that the total has any cause whatsoever."
  -- PUENTE: sus principios no exigen fundamento para la totalidad.
  noReqTotal : ¬ Req (M.Cont w0)
  -- "It's quite all right if you mean by explaining it, simply finding a cause for
  -- it." PUENTE: exige fundamento para algún particular contingente.
  reqParticular : ∃ y, M.Cont w0 y ∧ Req (fun z => z = y)
  -- "the scientist is finding out ... beginnings of causal chains -- first causes
  -- which haven't in themselves got causes. He does not assume that everything has a
  -- cause." (lo atribuye al científico y lo hace suyo en el diálogo).
  uncausedFirst : ∃ y, ST w0 y ∧ M.Cont w0 y ∧ ¬ ∃ X, M.G w0 X (fun z => z = y)
  -- Paráfrasis (condicional): "I could only admit a necessary being if there were a
  -- being whose existence it is self-contradictory to deny."
  noNecessary : ¬ ∃ x, M.NecEx w0 x

-- Salida teísta: retracta "the universe is just there" y `noNecessary` (0 ax.).
theorem russell_exit_theism_retracts (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Req : (M.D → Prop) → Prop)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D)
    (R : RussellCorpus M w0 ST Req) (hu : Profile314 M w0 ST Chancy Agential K Bad Wills u) :
    False :=
  match hu.1.1.2.2.2.2.2.2.2.2.2 with
  | ⟨X, hIP, _⟩ => R.totalUngrounded ⟨X, hIP.1⟩

-- Russell traza el corte de Carroll (particular exigido / totalidad no): viola la
-- ZAB-pluralidades, que es HIPÓTESIS del teorema del abismo (0 ax.).
theorem russell_violates_pluralZAB (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Req : (M.D → Prop) → Prop) (R : RussellCorpus M w0 ST Req) : ¬ PluralZAB M w0 Req :=
  fun hZ => match R.reqParticular with
  | ⟨y, hy, hR⟩ => R.noReqTotal ((hZ (fun z => z = y) (M.Cont w0)
      ⟨⟨y, rfl⟩, fun z e => by rw [e]; exact hy⟩ ⟨⟨y, hy⟩, fun _ h => h⟩
      (fun z e => by rw [e]; exact hy)).mp hR)

-- Y toma el cuerno individual de la tenaza: ¬LocalPSR y ¬A2 (0 ax.).
theorem russell_takes_exemption (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Req : (M.D → Prop) → Prop) (R : RussellCorpus M w0 ST Req) :
    ¬ LocalPSR M w0 ST ∧ ¬ M.AxA2 w0 :=
  match R.uncausedFirst with
  | ⟨y, hS, hC, hN⟩ =>
    ⟨fun hL => match hL y hS hC with | ⟨X, hX, _⟩ => hN ⟨X, hX⟩,
     fun h2 => hN (h2 (fun z => z = y) ⟨y, rfl⟩ (fun z e => by rw [e]; exact hC))⟩

-- HONESTIDAD: el corpus de Russell es CONSISTENTE (M_BruteWF con ReqFin). No retracta
-- nada; su precio es negar la ZAB-pluralidades (premisa NUESTRA) y una exención
-- individual que, con simetría, es arbitraria por automorfismos (§111).
theorem russell_corpus_consistent : RussellCorpus M_BruteWF .w0 ST_all ReqFin := by
  have hc : ∀ y : Nat, M_BruteWF.Cont .w0 y := fun _ => ⟨trivial, .w1, trivial, fun h => h⟩
  exact ⟨fun ⟨_, h⟩ => h,
    fun h => match h.2 with
      | ⟨l, hl⟩ => Nat.not_succ_le_self (listSum l)
          (mem_le_listSum l (listSum l + 1) ((hl (listSum l + 1)).mp (hc _))),
    ⟨(0 : Nat), hc 0, ⟨⟨_, rfl⟩, [0], fun y => ⟨fun e => by rw [e]; exact List.mem_singleton.mpr rfl,
      fun h => List.mem_singleton.mp h⟩⟩⟩,
    ⟨(0 : Nat), trivial, hc 0, fun ⟨_, h⟩ => h⟩,
    fun ⟨_, hz⟩ => hz.2 .w1 trivial⟩

-- ============================================================
-- 121. OPPY: naturalismo, opciones del estado inicial y coste del indeterminismo
-- ============================================================
-- OPPY, G. "Naturalism" (philarchive.org/archive/OPPN; cf. Naturalism and Religion,
-- Routledge 2018, cap. 2): "Metaphysical Naturalism: Natural reality exhausts causal
-- reality: there are none but natural causal entities with none but natural causal
-- properties."  PUENTE: todo miembro de un fundamento es natural (ST).
structure OppyCorpus (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop where
  natExhausts : ∀ X Y, M.G w0 X Y → ∀ x, X x → ST w0 x

-- Oppy NO afirma la contingencia universal: la deja ABIERTA. "'Uncaused Beginnings'
-- Revisited" (philarchive.org/archive/OPPUBR): "It is open to naturalists to suppose
-- that causal reality begins with the initial state of a necessarily existing entity:
-- the universe. Moreover, while it is open to naturalists to suppose that the initial
-- state of the universe—'the initial singularity'—is necessary, it is also open to
-- naturalists to suppose that the initial singularity is contingent." Allí mismo
-- enumera cuatro modelos: REGRESS, CIRCLE, NECESSARY INITIAL STATE, CONTINGENT
-- INITIAL STATE. Opción necesaria:
def OppyNecInitial (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop :=
  ∃ o, M.NecEx w0 o ∧ ST w0 o

-- (0) Naturalismo + núcleo (A2, A3) + contingencia de lo físico (STPrem) ⇒ ⊥ (0 ax.):
-- el fundamento de lo contingente tendría que ser natural y a se a la vez.
theorem oppy_core_retracts (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (O : OppyCorpus M w0 ST) (h2 : M.AxA2 w0) (h3 : M.AxA3) (hST : STPrem M w0 ST st) : False :=
  match Model.theorem1a_constructive_ground M w0 ⟨⟨st, hST.2⟩, h2, h3⟩ with
  | ⟨X, hG, ⟨u, hu⟩, hN, _⟩ =>
    match st_implies_cont_derived M w0 ST st hST.1 hST.2 u (O.natExhausts X _ hG u hu) with
    | ⟨_, v, hv, hn⟩ => (hN u hu).2 v hv hn

-- Salida teísta: retracta el naturalismo metafísico (0 ax.).
theorem oppy_exit_theism_retracts (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) (u : M.D)
    (O : OppyCorpus M w0 ST) (hu : Profile314 M w0 ST Chancy Agential K Bad Wills u) : False :=
  match hu.1.1.2.2.2.2.2.2.2.2.2 with
  | ⟨X, hIP, hX, _⟩ => hu.1.1.2.2.2.2.1 (O.natExhausts X _ hIP.1 u ((hX u).mpr rfl))

-- (a) Opción NECESARIA: es inconsistente con STPrem (contingencia de lo físico), que
-- es premisa NUESTRA (salida ¬STPrem del abismo), no tesis de Oppy (0 ax.).
theorem oppy_necessary_option_exit (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hN : OppyNecInitial M w0 ST) : ¬ STPrem M w0 ST st :=
  fun hST => match hN with
  | ⟨o, hNo, hSo⟩ => oppy_physical_necessary_impossible M w0 ST st hST o hNo hSo

-- (b) INDETERMINISMO. Con el núcleo, STPrem y "el azar necesita portador físico"
-- (nChance de NaturalistCommitments), el poder indeterminista del fundamento NO es
-- azar: su portador sería necesario y físico a la vez (clásico por theorem2c).
theorem ground_power_not_chancy (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (h2 : M.AxA2 w0) (h3 : M.AxA3) (hST : STPrem M w0 ST st)
    (hCh : ChanceNeedsST M w0 ST Chancy) :
    ∃ X, M.IndeterministicPower w0 X (M.Cont w0) ∧ (∀ u, X u → M.NecEx w0 u) ∧ ¬ Chancy X :=
  match Model.theorem2c_indeterministic_power M w0 ⟨⟨st, hST.2⟩, h2, h3⟩ with
  | ⟨X, hIP, hN⟩ => ⟨X, hIP, hN, fun hC => (match hCh X hC with
      | ⟨x, hx, hS⟩ => necEx_not_cont M w0 x (hN x hx)
          (st_implies_cont_derived M w0 ST st hST.1 hST.2 x hS))⟩

-- Precio exacto de Oppy bajo indeterminismo (base necesaria física + azar):
--  · base necesaria física ⇒ ¬STPrem (premisa nuestra; (a));
--  · base necesaria NO física ⇒ retracta `natExhausts` (oppy_core_retracts);
--  · azar sin portador ⇒ niega nChance (compromiso naturalista estándar, Papineau).
-- HONESTIDAD: la opción necesaria es CONSISTENTE con su corpus (M3 con u físico):
theorem oppy_corpus_consistent :
    OppyCorpus M3 .w0 ST_m3 ∧ OppyNecInitial M3 .w0 ST_m3 ∧ ¬ STPrem M3 .w0 ST_m3 .u :=
  ⟨⟨fun _ _ hG x hx => (hG.1 x).mp hx⟩,
   ⟨.u, ⟨trivial, fun v _ => by cases v <;> exact trivial⟩, rfl⟩,
   oppy_necessary_option_exit M3 .w0 ST_m3 .u ⟨.u, ⟨trivial, fun v _ => by cases v <;> exact trivial⟩, rfl⟩⟩
-- ...y la selección entre la hipótesis naturalista y la teísta queda EMPATADA por la
-- verosimilitud (`equal_footing`, §90): el empate es irreducible sin premisa de
-- selección. Opción CONTINGENTE: con WF + LocalPSR + STCont ⇒ ⊥ (tenaza); Oppy debe
-- tomar REGRESS (¬WF) o un inicio incausado (¬LocalPSR en un individuo), ambos ya
-- en su lista de modelos: no retracta nada, paga las premisas nuestras WF / ZAB.

-- ============================================================
-- 122. LAW: tesis de simetría vs dependencia asimétrica
-- ============================================================
-- LAW, S. (2010) "The evil-god challenge", Religious Studies 46: 353–373.
-- p. 360: "The symmetry thesis says that, when we load the scales correctly with all
-- the available evidence ... the two scales settle in roughly similar positions."
-- p. 373: "Now I do not claim that the symmetry thesis is true ... until they can
-- provide good grounds for supposing the symmetry thesis is false, they lack good
-- grounds for supposing that the good-god hypothesis is any more reasonable".
-- PUENTE: simetría = valores netos alcanzables no acotados para ambos creadores.
def LawSymmetry (Feas : Nat → Nat → Prop) : Prop :=
  (∀ n, ∃ g s, Feas g s ∧ s + n ≤ g) ∧ (∀ n, ∃ g s, Feas g s ∧ g + n ≤ s)

-- Con dependencia asimétrica la simetría cae (0 ax.).
theorem law_symmetry_retracts (Feas : Nat → Nat → Prop) (h : AsymDep Feas) :
    ¬ LawSymmetry Feas :=
  fun hS => (law_asymmetry Feas h).2.2 hS.2

-- Sin dependencia asimétrica la simetría es consistente (0 ax.). HONESTIDAD: Law NO
-- afirma la simetría (p. 373), sólo exige razones; `law_asymmetry` es esa razón,
-- condicionada a AsymDep (premisa nuestra, NEGABLE: `law_mut_no_asym`). Law no retracta.
theorem law_symmetry_consistent : LawSymmetry (fun _ _ => True) :=
  ⟨fun n => ⟨n, 0, trivial, by rw [Nat.zero_add]; exact Nat.le_refl n⟩,
   fun n => ⟨0, n, trivial, by rw [Nat.zero_add]; exact Nat.le_refl n⟩⟩

-- ============================================================
-- 123. DICOTOMÍA: contramodelo de propensión no agencial y su precio
-- ============================================================
-- En M3 hay poder indeterminista del fundamento; con Chancy = Agential = ∅ (una
-- "propensión" que no es ni azar ni agencia) la Dicotomía falla (clásico, theorem2c).
theorem dichotomy_countermodel :
    ¬ Dichotomy M3 .w0 (fun _ => False) (fun _ => False) ∧
    ∃ X, M3.IndeterministicPower .w0 X (M3.Cont .w0) ∧ (∀ y, X y → M3.NecEx .w0 y) :=
  match Model.theorem2c_indeterministic_power M3 .w0 m3_core with
  | ⟨X, hIP, hN⟩ => ⟨fun hD => (hD X hIP).elim id id, X, hIP, hN⟩

-- Una sola "tirada" (la totalidad contingente ocurre una vez): la frecuencia de un
-- resultado es 0/1 o 1/1, así que una propensión intermedia NO la fija ninguna
-- frecuencia (0 ax.). Una propensión sin portador físico y sin repetición no es azar
-- en el sentido de nChance.
theorem unique_trial_freq (k : Nat) (h : k ≤ 1) : k = 0 ∨ k = 1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ m =>
    cases m with
    | zero => exact Or.inr rfl
    | succ j => exact (Nat.not_succ_le_zero j (Nat.le_of_succ_le_succ h)).elim

-- PRECIO de negar la Dicotomía (lo pagamos NOSOTROS si la negamos; es premisa nuestra,
-- Swinburne): el resto de premisas da igual un fundamento único, necesario, ilimitado,
-- incausado, no físico, con poder indeterminista no azaroso (`oppy_concedes_ground`,
-- §98), y ese poder NO es azar (`ground_power_not_chancy`). Lo único que se pierde
-- es la agencia. Precio para el rival: aceptar una tercera clase de poder
-- (propensión no física, no frecuencial, no agencial) sobre un ser a se.
theorem dichotomy_price :
    type_of% oppy_concedes_ground ∧ type_of% ground_power_not_chancy ∧
    type_of% unique_trial_freq :=
  ⟨oppy_concedes_ground, ground_power_not_chancy, unique_trial_freq⟩

-- ============================================================
-- 124. ZAB DEBILITADA: lo mínimo que usan P5–P7 (y P10/omnipotencia)
-- ============================================================
-- La TENAZA (§110) no usa ZAB en absoluto (tenaza_naturalist, hume_wf_retracts: 0 ax.).
-- P5–P7 sólo usan: (i) estabilidad modal DIAGONAL (cada ser a se existe en toda etapa
-- alcanzable) y (ii) existencia+unicidad del fundamento EN w0 (etapa 0).
def ZABMin (M : Model) (w0 : M.W) : Prop :=
  (∀ x, M.NecExConstructive w0 x → ∀ n v, Reach M n w0 v → M.E v x) ∧
  (∀ x, M.NecExConstructive w0 x → ∀ Y : M.D → Prop, (∃ y, Y y) →
    (∀ y, Y y → M.Cont w0 y) → (∃ X, M.G w0 X Y) ∧ ∀ X, M.G w0 X Y → ∀ z, X z ↔ z = x)

-- P10/omnipotencia (supreme311_theorem) usan además la etapa 1 (mundos accesibles).
def ZAB1 (M : Model) (w0 : M.W) : Prop :=
  ZABMin M w0 ∧
  ∀ x, M.NecExConstructive w0 x → ∀ v, M.R w0 v → ∀ Y : M.D → Prop, (∃ y, Y y) →
    (∀ y, Y y → M.Cont v y) → (∃ X, M.G v X Y) ∧ ∀ X, M.G v X Y → ∀ z, X z ↔ z = x

theorem zab_to_min (M : Model) (w0 : M.W) (h : ZeroArbitraryBoundary M w0) : ZABMin M w0 :=
  ⟨fun x hx n v hr => (h x x hx hx n v hr).1, fun x hx Y hNE hAll => (h x x hx hx 0 w0 rfl).2 Y hNE hAll⟩

theorem zab_to_zab1 (M : Model) (w0 : M.W) (h : ZeroArbitraryBoundary M w0) : ZAB1 M w0 :=
  ⟨zab_to_min M w0 h, fun x hx v hv Y hNE hAll => (h x x hx hx 1 v ⟨v, hv, rfl⟩).2 Y hNE hAll⟩

-- P7 desde ZABMin (0 ax.).
theorem zabmin_clarke (M : Model) (w0 : M.W) (h : ZABMin M w0) : ClarkeRC M w0 :=
  fun u hu n w v hr hwv _ => h.1 u hu (n + 1) v (reach_snoc M n w0 w v hr hwv)

-- P5 desde ZABMin + A1 (0 ax.).
theorem zabmin_uniqueNec (M : Model) (w0 : M.W) (h : ZABMin M w0) (hA1 : M.AxA1 w0) :
    UniqueNecC M w0 := by
  intro x y hx hy
  cases hA1 with
  | intro a ha =>
    have hY : ∀ y', (fun z => z = a) y' → M.Cont w0 y' := fun y' e => by rw [e]; exact ha
    have h1 := h.2 x hx (fun z => z = a) ⟨a, rfl⟩ hY
    have h2 := h.2 y hy (fun z => z = a) ⟨a, rfl⟩ hY
    cases h1.1 with
    | intro X hX => exact ((h2.2 X hX x).mp ((h1.2 X hX x).mpr rfl))

-- P6 (en w0) desde ZABMin (extensionalidad).
theorem zabmin_distDown (M : Model) (w0 : M.W) (h : ZABMin M w0) (x : M.D)
    (hx : M.NecExConstructive w0 x) : DistDownCont M w0 := by
  intro X Y0 hG hNE hAll
  have hC : ∃ y, M.Cont w0 y := match hNE with | ⟨y, hy⟩ => ⟨y, hAll y hy⟩
  have hX := h.2 x hx (M.Cont w0) hC (fun _ h => h)
  have hY := h.2 x hx Y0 hNE hAll
  cases hY.1 with
  | intro X' hX' =>
    have e : X' = X := funext fun z => propext ((hY.2 X' hX' z).trans (hX.2 X hG z).symm)
    rw [← e]
    exact hX'

-- ---------- Mutante 1: ZABMin sin ZAB1 (frontera en la etapa 1) ----------
inductive WM where | m0 | m1
inductive DM where | u | a | b

def EM : WM → DM → Prop
  | _, .u => True
  | .m0, .a => True
  | .m1, .b => True
  | _, _ => False

def MZMin : Model where
  W := WM
  R := fun _ _ => True
  D := DM
  E := EM
  G := fun v X Y => v = .m0 ∧ (∀ x, X x ↔ x = .u) ∧ (∃ y, Y y) ∧ ∀ y, Y y → EM v y ∧ y ≠ .u

theorem mzmin_u (v : WM) : EM v .u := by cases v <;> exact trivial

theorem mzmin_ase (x : DM) (h : MZMin.NecExConstructive .m0 x) : x = .u := by
  cases x with
  | u => rfl
  | a => exact (h.2 .m1 trivial (fun h => h)).elim
  | b => exact (h.1).elim

theorem mzmin_sep : ZABMin MZMin .m0 ∧ ¬ ZAB1 MZMin .m0 ∧ ¬ ZeroArbitraryBoundary MZMin .m0 := by
  have hMin : ZABMin MZMin .m0 := by
    refine ⟨fun x hx n v _ => ?_, fun x hx Y hNE hAll => ?_⟩
    · rw [mzmin_ase x hx]; exact mzmin_u v
    · rw [mzmin_ase x hx]
      refine ⟨⟨fun z => z = .u, rfl, fun _ => Iff.rfl, hNE, fun y hy => ⟨(hAll y hy).1, fun e => ?_⟩⟩,
        fun X hX z => hX.2.1 z⟩
      rw [e] at hy
      match (hAll _ hy).2 with
      | ⟨w, _, hn⟩ => exact hn (mzmin_u w)
  have hNot1 : ¬ ZAB1 MZMin .m0 := fun h1 => by
    have hu : MZMin.NecExConstructive .m0 .u := ⟨trivial, fun v _ hn => hn (mzmin_u v)⟩
    cases ((h1.2 .u hu .m1 trivial (fun y => y = .b) ⟨.b, rfl⟩
        (fun y hy => by rw [hy]; exact ⟨trivial, .m0, trivial, fun h => h⟩)).1) with
    | intro X hX => cases hX.1
  exact ⟨hMin, hNot1, fun h => hNot1 (zab_to_zab1 _ _ h)⟩

-- ---------- Mutante 2: ZAB1 sin ZAB (frontera en la etapa 2: MZab, §91) ----------
theorem mzab_ase (x : DZ) (h : MZab.NecExConstructive .z0 x) : x = .u := by
  cases x with
  | u => rfl
  | a => exact (h.2 .z1 trivial (fun h => h)).elim
  | b => exact (h.1).elim
  | c => exact (h.1).elim

theorem mzab_zab1 : ZAB1 MZab .z0 ∧ ¬ ZeroArbitraryBoundary MZab .z0 := by
  have hNotU : ∀ (v : WZ) (y : DZ), MZab.Cont v y → y ≠ .u := fun v y hC e => by
    rw [e] at hC; exact mzab_not_cont_u v hC
  refine ⟨⟨⟨fun x hx n v _ => ?_, fun x hx Y hNE hAll => ?_⟩, fun x hx v hv Y hNE hAll => ?_⟩,
    mzab_separation.2.2.2.2.2⟩
  · rw [mzab_ase x hx]; exact mzab_u_everywhere v
  · rw [mzab_ase x hx]
    exact ⟨⟨fun z => z = .u, Or.inl rfl, fun _ => Iff.rfl, hNE,
      fun y hy => ⟨(hAll y hy).1, hNotU _ y (hAll y hy)⟩⟩, fun X hX z => hX.2.1 z⟩
  · rw [mzab_ase x hx]
    have e : v = .z1 := by
      cases v with
      | z1 => rfl
      | z0 => exact hv.elim
      | z2 => exact hv.elim
      | z3 => exact hv.elim
    subst e
    exact ⟨⟨fun z => z = .u, Or.inr rfl, fun _ => Iff.rfl, hNE,
      fun y hy => ⟨(hAll y hy).1, hNotU _ y (hAll y hy)⟩⟩, fun X hX z => hX.2.1 z⟩

-- Jerarquía estricta: ZAB ⇒ ZAB1 ⇒ ZABMin, ninguna conversa. HONESTIDAD: la
-- invariancia por automorfismos + no rigidez NO basta (§111: `invariance_not_pluralZAB`,
-- `rigid_all_invariant`); la PluralZAB no interviene en P5–P7 (sólo en la rama bruta).
-- El teorema maestro conserva ZAB en `Premises311` (no se refactoriza aquí).
theorem zab_hierarchy :
    type_of% zab_to_zab1 ∧ type_of% zab_to_min ∧ type_of% mzmin_sep ∧ type_of% mzab_zab1 ∧
    type_of% zabmin_clarke ∧ type_of% zabmin_uniqueNec ∧ type_of% zabmin_distDown :=
  ⟨zab_to_zab1, zab_to_min, mzmin_sep, mzab_zab1, zabmin_clarke, zabmin_uniqueNec, zabmin_distDown⟩

-- ============================================================
-- 125. TEOREMA DEL ABISMO v3.15 y HOJA DE RETRACTACIONES
-- ============================================================
-- Novedad: en la rama del hecho bruto se añade la TENAZA HUMEANA (sin "físico"):
-- con WF, "whatever is may not be" y la PSR individual no pueden valer a la vez.
theorem abyss_theorem_v315 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (Req : (M.D → Prop) → Prop) (Evid : M.D → Prop)
    (hPZ : PluralZAB M w0 Req) (hVer : Veridical M w0 Req) :
    (∃ u, Profile314 M w0 ST Chancy Agential K Bad Wills u ∧
        ∀ v, Profile314 M w0 ST Chancy Agential K Bad Wills v → v = u) ∨
    (¬ M.AxA2 w0 ∧ (∀ b, M.Cont w0 b → ¬ Warranted M w0 Req Evid b) ∧
        (PluralZABG M w0 → ∀ Y, ContPlural M w0 Y → ¬ ∃ X, M.G w0 X Y) ∧
        (WellFounded (inducedSG M w0) → STCont M w0 ST → ST w0 st → ¬ LocalPSR M w0 ST) ∧
        (∀ a, M.E w0 a → WellFounded (inducedSG M w0) →
          (∀ x, M.E w0 x → ∃ v, M.R w0 v ∧ ¬ M.E v x) → ¬ IndPSR M w0)) ∨
    ¬ LimitRequiresExternalDep M w0 ∨
    ¬ M.AxA3 ∨
    ¬ STPrem M w0 ST st ∨
    ¬ GDG M w0 ∨
    ¬ ChanceNeedsST M w0 ST Chancy ∨
    ¬ ZeroArbitraryBoundary M w0 ∨
    (¬ Dichotomy M w0 Chancy Agential ∧
        ∃ u, FirstGround M w0 ST Chancy (fun _ => True) u ∧
          ∀ v, FirstGround M w0 ST Chancy (fun _ => True) v → v = u) ∨
    ¬ PracticalKnowledge2 M w0 K Agential ∨
    (¬ PrivativeTheory Good Bad ∧
        (EvilArgDiscriminates Good Bad w0 → ∀ g, Good g → ¬ g w0)) ∨
    ¬ EndsPositive M w0 Good Wills :=
  match abyss_theorem_v314 M w0 ST st Chancy Agential K Good Bad Wills Req Evid hPZ hVer with
  | Or.inl h => Or.inl h
  | Or.inr (Or.inl h) => Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
      fun a ha hWF hMay hInd => hume_wf_retracts M w0 ⟨hMay, hInd⟩ a ha hWF⟩)
  | Or.inr (Or.inr h) => Or.inr (Or.inr h)

-- HOJA DE RETRACTACIONES (columna "tesis propia que retracta").
--  Salida del abismo        | Carroll 2018       | Hume                 | Russell 1948          | Oppy                 | Law 2010
--  ∃ perfil (teísta)        | noNecessary (p.14, | mayNotBe (Enq.12.28) | totalUngrounded,      | natExhausts (OPPN)   | — (no afirma la
--                           |  p.16)             |                      |  noNecessary          |                      |  simetría, p.373)
--  hecho bruto + WF         | localExpl/physCont | mayNotBe/causalMaxim | — (ya niega LocalPSR) | — (sus 4 modelos ya  | —
--   (tenaza)                |  (p.3/p.14)        |  (carta 1754)        |                       |  la evitan)          |
--  hecho bruto + PluralZAB  | — (precio: ZAB)    | —                    | — (precio: PluralZAB, | —                    | —
--                           |                    |                      |  premisa nuestra)     |                      |
--  ¬WF (regreso)            | nada (paga ¬WF)    | separabilidad T1.1.7.3 SÓLO vía PUENTE a Patchwork | nada | REGRESS ∈ su lista | —
--  ¬STPrem (necesario fís.) | physCont (p.14)    | mayNotBe             | noNecessary           | nada (opción abierta, OPPUBR) | —
--  ¬AsymDep (Law)           | —                  | —                    | —                     | —                    | nada (precio: negar AsymDep)
--  Corpus CONSISTENTE con alguna salida: Carroll (¬WF), Hume (¬WF, Cleanthes D 9.8–9.9),
--  Russell (¬PluralZAB + exención), Oppy (¬STPrem), Law (¬AsymDep). Ninguno queda
--  refutado por su propio corpus: la retractación sólo se fuerza en las salidas marcadas.
theorem retraction_sheet :
    type_of% carroll_exit_theism_retracts ∧ type_of% carroll_wf_retracts ∧
    type_of% carroll_corpus_consistent ∧
    type_of% hume_exit_theism_retracts ∧ type_of% hume_wf_retracts ∧
    type_of% hume_separability_retracts ∧ type_of% hume_corpus_consistent ∧
    type_of% russell_exit_theism_retracts ∧ type_of% russell_violates_pluralZAB ∧
    type_of% russell_takes_exemption ∧ type_of% russell_corpus_consistent ∧
    type_of% oppy_exit_theism_retracts ∧ type_of% oppy_core_retracts ∧
    type_of% oppy_necessary_option_exit ∧ type_of% ground_power_not_chancy ∧
    type_of% oppy_corpus_consistent ∧ type_of% equal_footing ∧
    type_of% law_symmetry_retracts ∧ type_of% law_symmetry_consistent :=
  ⟨carroll_exit_theism_retracts, carroll_wf_retracts, carroll_corpus_consistent,
   hume_exit_theism_retracts, hume_wf_retracts, hume_separability_retracts, hume_corpus_consistent,
   russell_exit_theism_retracts, russell_violates_pluralZAB, russell_takes_exemption,
   russell_corpus_consistent, oppy_exit_theism_retracts, oppy_core_retracts,
   oppy_necessary_option_exit, ground_power_not_chancy, oppy_corpus_consistent, equal_footing,
   law_symmetry_retracts, law_symmetry_consistent⟩

-- FICHA v3.15.
theorem abyss_sheet_v315 :
    type_of% abyss_sheet_v314 ∧ type_of% abyss_theorem_v315 ∧ type_of% retraction_sheet ∧
    type_of% dichotomy_countermodel ∧ type_of% dichotomy_price ∧ type_of% zab_hierarchy :=
  ⟨abyss_sheet_v314, abyss_theorem_v315, retraction_sheet, dichotomy_countermodel,
   dichotomy_price, zab_hierarchy⟩

-- ============================================================
-- 126. CONSISTENCIA y MUTANTES v3.15
-- ============================================================
-- La consistencia de las premisas sigue siendo `abyss_consistent_v314` (MInfGround);
-- se añade la cláusula humeana: allí vale WF + IndPSR, luego "whatever is may not be"
-- FALLA en MInfGround (hay un ser necesario) — como debe.
theorem abyss_consistent_v315 :
    type_of% abyss_consistent_v314 ∧
    ¬ (∀ x, MInfGround.E (0 : Nat) x → ∃ v, MInfGround.R (0 : Nat) v ∧ ¬ MInfGround.E v x) :=
  ⟨abyss_consistent_v314, fun hMay =>
    hume_wf_retracts MInfGround (0 : Nat) ⟨hMay, inf_indPSR⟩ (some 1) inf_cont_some1.1 inf_wf⟩

theorem abyss_mutants_v315 :
    type_of% abyss_mutants_v314 ∧ type_of% mzmin_sep ∧ type_of% mzab_zab1 ∧
    type_of% dichotomy_countermodel ∧ type_of% law_symmetry_consistent ∧
    type_of% hume_corpus_consistent ∧ type_of% russell_corpus_consistent ∧
    type_of% oppy_corpus_consistent ∧ type_of% carroll_corpus_consistent :=
  ⟨abyss_mutants_v314, mzmin_sep, mzab_zab1, dichotomy_countermodel, law_symmetry_consistent,
   hume_corpus_consistent, russell_corpus_consistent, oppy_corpus_consistent,
   carroll_corpus_consistent⟩

-- ============================================================
-- 127. TABLA `#print axioms` v3.15 (Lean 4.36.0, teoremas de §118–§126)
-- ============================================================
--   carroll_exit_theism_retracts             CONSTRUCTIVO (0 axiomas)
--   carroll_wf_retracts                      CONSTRUCTIVO (0 axiomas)
--   carroll_corpus_consistent                SIN ELECCIÓN (propext)
--   hume_wf_retracts                         CONSTRUCTIVO (0 axiomas)
--   hume_exit_theism_retracts                CONSTRUCTIVO (0 axiomas)
--   hume_corpus_consistent                   SIN ELECCIÓN (propext)
--   hume_separability_retracts               CLÁSICO (propext, Classical.choice, Quot.sound)
--   russell_exit_theism_retracts             CONSTRUCTIVO (0 axiomas)
--   russell_violates_pluralZAB               CONSTRUCTIVO (0 axiomas)
--   russell_takes_exemption                  CONSTRUCTIVO (0 axiomas)
--   russell_corpus_consistent                SIN ELECCIÓN (propext)
--   oppy_core_retracts                       CONSTRUCTIVO (0 axiomas)
--   oppy_exit_theism_retracts                CONSTRUCTIVO (0 axiomas)
--   oppy_necessary_option_exit               CONSTRUCTIVO (0 axiomas)
--   ground_power_not_chancy                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   oppy_corpus_consistent                   CONSTRUCTIVO (0 axiomas)
--   law_symmetry_retracts                    CONSTRUCTIVO (0 axiomas)
--   law_symmetry_consistent                  CONSTRUCTIVO (0 axiomas)
--   dichotomy_countermodel                   CLÁSICO (propext, Classical.choice, Quot.sound)
--   unique_trial_freq                        CONSTRUCTIVO (0 axiomas)
--   dichotomy_price                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   zab_to_min                               CONSTRUCTIVO (0 axiomas)
--   zab_to_zab1                              CONSTRUCTIVO (0 axiomas)
--   zabmin_clarke                            CONSTRUCTIVO (0 axiomas)
--   zabmin_uniqueNec                         CONSTRUCTIVO (0 axiomas)
--   zabmin_distDown                          SIN ELECCIÓN (propext, Quot.sound)
--   mzmin_u                                  SIN ELECCIÓN (propext)
--   mzmin_ase                                SIN ELECCIÓN (propext)
--   mzmin_sep                                SIN ELECCIÓN (propext)
--   mzab_ase                                 SIN ELECCIÓN (propext)
--   mzab_zab1                                SIN ELECCIÓN (propext)
--   zab_hierarchy                            SIN ELECCIÓN (propext, Quot.sound)
--   abyss_theorem_v315                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   retraction_sheet                         CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_sheet_v315                         CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_consistent_v315                    SIN ELECCIÓN (propext, Quot.sound)
--   abyss_mutants_v315                       CLÁSICO (propext, Classical.choice, Quot.sound)
-- Ningún axioma propio; ningún sorry.

-- ============================================================
-- 128. DILEMA DE HEMPEL contra la salida de Oppy (¬STPrem)
-- ============================================================
-- Criterios REALES de fisicalidad (cualquiera basta): tener una parte contingente,
-- estar acoplado a un contingente, fijar algún hecho contingente, o existir sólo en
-- mundos con una estructura física `Struct` que es ella misma contingente.
def PhysCrit (M : Model) (w0 : M.W) (Struct : M.W → Prop) (s : M.D) : Prop :=
  ComposedOfContingent M w0 s ∨ CoupledToContingent M w0 s ∨ FixesContingent M w0 s ∨
  (Struct w0 ∧ (∃ v, M.R w0 v ∧ ¬ Struct v) ∧ ∀ v, M.R w0 v → M.E v s → Struct v)

-- Un ser necesario no cumple NINGUNO (0 ax.; usa oppy_price, cuya raíz es theorem2a/2b).
theorem oppy_physical_vacuous (M : Model) (w0 : M.W) (s : M.D) (hN : M.NecEx w0 s)
    (Struct : M.W → Prop) : ¬ PhysCrit M w0 Struct s := fun h =>
  match h with
  | Or.inl h1 => (oppy_price M w0 s hN).1 h1
  | Or.inr (Or.inl h2) => (oppy_price M w0 s hN).2.1 h2
  | Or.inr (Or.inr (Or.inl h3)) => (oppy_price M w0 s hN).2.2.1 h3
  | Or.inr (Or.inr (Or.inr ⟨_, ⟨v, hv, hn⟩, hall⟩)) => hn (hall v hv (hN.2 v hv))

-- DILEMA (clásico): para cualquier etiqueta "físico" `Phys`, o bien lo físico existente
-- es contingente (⇒ la premisa STCont/STPrem), o bien la etiqueta la lleva un ser
-- necesario que es INDISCERNIBLE por todo criterio físico del fundamento clásico.
theorem hempel_dilemma (M : Model) (w0 : M.W) (Phys : M.D → Prop) :
    (∀ s, Phys s → M.E w0 s → M.Cont w0 s) ∨
    ∃ s, Phys s ∧ M.NecEx w0 s ∧ (∀ Struct, ¬ PhysCrit M w0 Struct s) ∧
      ∀ u, M.NecEx w0 u → ∀ Struct, (PhysCrit M w0 Struct s ↔ PhysCrit M w0 Struct u) := by
  cases Classical.em (∀ s, Phys s → M.E w0 s → M.Cont w0 s) with
  | inl h => exact Or.inl h
  | inr h =>
    refine Or.inr (Classical.byContradiction fun hno => h fun s hP hE => ?_)
    refine Classical.byContradiction fun hC => hno ⟨s, hP, ?_, ?_, ?_⟩
    · exact ⟨hE, fun v hv => Classical.byContradiction fun hn => hC ⟨hE, v, hv, hn⟩⟩
    · exact oppy_physical_vacuous M w0 s ⟨hE, fun v hv => Classical.byContradiction fun hn => hC ⟨hE, v, hv, hn⟩⟩
    · intro u hu Struct
      exact ⟨fun hs => (oppy_physical_vacuous M w0 s
          ⟨hE, fun v hv => Classical.byContradiction fun hn => hC ⟨hE, v, hv, hn⟩⟩ Struct hs).elim,
        fun hs => (oppy_physical_vacuous M w0 u hu Struct hs).elim⟩

-- En M3 el "físico" de Oppy (ST_m3: u) y el fundamento clásico (ST_a: u no físico) son
-- EL MISMO individuo del MISMO modelo; sólo cambia la etiqueta (0 ax.).
theorem oppy_label_only :
    ST_m3 .w0 .u ∧ ¬ ST_a .w0 .u ∧ M3.NecEx .w0 .u ∧ ∀ Struct, ¬ PhysCrit M3 .w0 Struct .u :=
  have hN : M3.NecEx .w0 .u := ⟨trivial, fun v _ => by cases v <;> exact trivial⟩
  ⟨rfl, fun h => D3.noConfusion h, hN, oppy_physical_vacuous M3 .w0 .u hN⟩

-- MUTANTE: un criterio que NO exige contingencia de la estructura (no se sigue de los
-- teoremas) sí lo cumple el necesario: muere por la premisa clave (Struct contingente).
def PhysCritWeak (M : Model) (w0 : M.W) (Struct : M.W → Prop) (s : M.D) : Prop :=
  ∀ v, M.R w0 v → M.E v s → Struct v

theorem hempel_mutant :
    PhysCritWeak M3 .w0 (fun _ => True) .u ∧ ¬ PhysCrit M3 .w0 (fun _ => True) .u :=
  ⟨fun _ _ _ => trivial, oppy_label_only.2.2.2 _⟩

-- ============================================================
-- 129. PROPENSIÓN CIEGA (¬Dichotomy): Kolmogorov (§90) + Erlangen (§111)
-- ============================================================
-- Mundos = índices 0..N-1 (N = 2^n). Propensión = peso p : Nat → Nat.
def swp (i j x : Nat) : Nat := if x = i then j else if x = j then i else x

-- Invariancia bajo transposiciones (generan todas las permutaciones). PREMISA de
-- simetría por defecto: es la medida uniforme como "default" (tu quoque de §90 ya
-- reconocido); en un espacio con estructura rígida la invariancia es trivial (§111).
def InvPerm (p : Nat → Nat) (N : Nat) : Prop :=
  ∀ i j x, i < N → j < N → x < N → p (swp i j x) = p x

-- Invariante ⇒ uniforme (0 ax.).
theorem uniform_of_inv (p : Nat → Nat) (N : Nat) (h : InvPerm p N) (i : Nat) (hi : i < N) :
    p i = p 0 := by
  have h0 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have e : swp 0 i 0 = i := rfl
  have := h 0 i 0 h0 hi h0
  rw [e] at this
  exact this

-- Uniforme ⇒ masa legaliforme (peso p0 por mundo) < p0 · 2^(k+1-n) del total (0/p).
theorem uniform_lawlike (dec : Nat → Nat) (n k p0 : Nat) (hk : k + 1 ≤ n) (hp : 0 < p0) :
    p0 * (cntB (2 ^ n) (img dec (geomSum (k + 1))) * 2 ^ (n - (k + 1))) < p0 * 2 ^ n :=
  Nat.mul_lt_mul_of_pos_left (lawlike_fraction dec n k hk) hp

-- Selección por una propiedad V (estructural o de valor): mínima.
def SelectsByValue (p : Nat → Nat) (V : Nat → Prop) (N : Nat) : Prop :=
  ∀ i j, i < N → j < N → V i → ¬ V j → p j < p i

-- TRILEMA (clásico): o la propensión es uniforme (caos: `uniform_lawlike`), o no es
-- invariante (parámetro arbitrario sobre lo a se) y entonces SELECCIONA por alguna V.
-- HONESTIDAD: el tercer cuerno es TRIVIAL en esta forma mínima (V puede ser "pesar más
-- que j"); que V sea un VALOR o una propiedad estructural independiente (p. ej.
-- legaliformidad) no lo decide la lógica: sólo es "mínimamente agencial".
theorem blind_propensity_trilemma (p : Nat → Nat) (N : Nat) :
    (∀ i, i < N → p i = p 0) ∨
    (¬ InvPerm p N ∧ ∃ V : Nat → Prop, SelectsByValue p V N ∧ (∃ i, i < N ∧ V i) ∧
      ∃ j, j < N ∧ ¬ V j) := by
  cases Classical.em (∀ i, i < N → p i = p 0) with
  | inl h => exact Or.inl h
  | inr h =>
    refine Or.inr ⟨fun hI => h (uniform_of_inv p N hI), ?_⟩
    have ex : ∃ i, i < N ∧ p i ≠ p 0 :=
      Classical.byContradiction fun hn => h fun i hi =>
        Classical.byContradiction fun hne => hn ⟨i, hi, hne⟩
    match ex with
    | ⟨i, hi, hne⟩ =>
      have h0 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
      cases Nat.lt_or_gt_of_ne hne with
      | inl hlt =>
        exact ⟨fun x => p i < p x, fun a b _ _ ha hb =>
          Nat.lt_of_le_of_lt (Nat.le_of_not_lt hb) ha, ⟨0, h0, hlt⟩, ⟨i, hi, Nat.lt_irrefl _⟩⟩
      | inr hgt =>
        exact ⟨fun x => p 0 < p x, fun a b _ _ ha hb =>
          Nat.lt_of_le_of_lt (Nat.le_of_not_lt hb) ha, ⟨i, hi, hgt⟩, ⟨0, h0, Nat.lt_irrefl _⟩⟩

-- Mutantes: una propensión uniforme (invariante) y una sesgada (no invariante, selecciona
-- el mundo 0); la sesgada muere por la premisa de invariancia (0 ax.).
def pBias : Nat → Nat
  | 0 => 2
  | _ + 1 => 1

theorem propensity_mutants :
    InvPerm (fun _ => 1) 2 ∧ ¬ InvPerm pBias 2 ∧ SelectsByValue pBias (fun x => x = 0) 2 := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun h => ?_, fun i j _ _ hi hj => ?_⟩
  · have e := uniform_of_inv pBias 2 h 1 (Nat.lt_succ_self 1)
    exact Nat.noConfusion (Nat.succ.inj e)
  · rw [hi]
    cases j with
    | zero => exact (hj rfl).elim
    | succ m => exact Nat.lt_succ_self 1

-- ============================================================
-- 130. REGRESO SIN DONANTE (¬WF): fuentes originarias
-- ============================================================
-- x es FUENTE en S si está en S y ningún miembro de S lo fundamenta (no presupone WF).
def SourceIn (M : Model) (w0 : M.W) (S : M.D → Prop) (x : M.D) : Prop :=
  S x ∧ ¬ ∃ y, S y ∧ inducedSG M w0 y x

-- Fuente originaria: existente cuya existencia no la funda otro existente.
def OriginatingSource (M : Model) (w0 : M.W) (x : M.D) : Prop := SourceIn M w0 (M.E w0) x

-- En toda cadena descendente, ningún eslabón es fuente de la cadena (0 ax.).
theorem no_source_chain (M : Model) (w0 : M.W) (s : Nat → M.D)
    (hs : ∀ n, inducedSG M w0 (s (n + 1)) (s n)) (S : M.D → Prop) (hS : ∀ n, S (s n)) :
    ∀ n, ¬ SourceIn M w0 S (s n) :=
  fun n h => h.2 ⟨s (n + 1), hS (n + 1), hs n⟩

-- En M_Carroll_Local NO hay ninguna fuente originaria: existencia prestada sin donante.
theorem no_source_regress : ∀ x : Nat, ¬ OriginatingSource M_Carroll_Local .w0 x :=
  fun x h => h.2 ⟨x + 1, trivial, carroll_descending x⟩

-- WF ⇔ todo conjunto no vacío tiene fuente (clásico; versión general).
theorem wf_iff_minimal {α : Type} (r : α → α → Prop) :
    WellFounded r ↔ ∀ S : α → Prop, (∃ x, S x) → ∃ x, S x ∧ ¬ ∃ y, S y ∧ r y x := by
  constructor
  · intro hWF S hne
    have key : ∀ y, Acc r y → S y → ∃ x, S x ∧ ¬ ∃ z, S z ∧ r z x := by
      intro y hacc
      induction hacc with
      | intro y _ ih =>
        intro hy
        exact Classical.byCases (fun hh : ∃ z, S z ∧ r z y => match hh with
          | ⟨z, hz, hr⟩ => ih z hr hz) (fun hh => ⟨y, hy, hh⟩)
    match hne with
    | ⟨a, ha⟩ => exact key a (hWF.apply a) ha
  · intro h
    refine ⟨fun a => Classical.byContradiction fun hna => ?_⟩
    match h (fun x => ¬ Acc r x) ⟨a, hna⟩ with
    | ⟨x, hx, hmin⟩ =>
      exact hx (Acc.intro x fun y hy => Classical.byContradiction fun hny => hmin ⟨y, hny, hy⟩)

theorem wf_iff_source (M : Model) (w0 : M.W) :
    WellFounded (inducedSG M w0) ↔
      ∀ S : M.D → Prop, (∃ x, S x) → ∃ x, SourceIn M w0 S x :=
  wf_iff_minimal (inducedSG M w0)

-- Mutante no trivial: en M3 hay fuente originaria (u) y la fundamentación es WF (0 ax.).
theorem source_mutant : OriginatingSource M3 .w0 .u ∧ WellFounded (inducedSG M3 .w0) :=
  ⟨⟨trivial, fun ⟨_, _, _, _, hG, _, hY⟩ => (hG.2.2 .u hY).2 rfl⟩, m3_inducedSG_wf⟩

-- HONESTIDAD: "hay una fuente originaria" NO implica WF (una fuente y, aparte, un
-- regreso): MSrcReg (0 ax. / p).
def GSrc : W2 → (Option Nat → Prop) → (Option Nat → Prop) → Prop := fun w X Y =>
  w = .w0 ∧ ∃ n, (∀ x, X x ↔ x = some (n + 1)) ∧ ∀ y, Y y ↔ y = some n

def MSrcReg : Model where
  W := W2
  R := fun _ _ => True
  D := Option Nat
  E := fun w _ => w = .w0
  G := GSrc

theorem srcreg_not_wf : ¬ WellFounded (inducedSG MSrcReg .w0) := by
  intro hWF
  have key : ∀ x, Acc (inducedSG MSrcReg .w0) x → ∀ n, x = some n → False := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      intro n e
      exact ih (some (n + 1)) ⟨fun z => z = some (n + 1), fun z => z = some n,
        ⟨rfl, n, fun _ => Iff.rfl, fun _ => Iff.rfl⟩, rfl, e⟩ (n + 1) rfl
  exact key (some 0) (hWF.apply _) 0 rfl

theorem srcreg_mutant : OriginatingSource MSrcReg .w0 none ∧ ¬ WellFounded (inducedSG MSrcReg .w0) :=
  ⟨⟨rfl, fun ⟨_, _, _, _, hG, _, hY⟩ => match hG.2 with
    | ⟨_, _, hY'⟩ => (fun e => by cases e) ((hY' none).mp hY)⟩, srcreg_not_wf⟩
-- El humeano PUEDE aceptar dependencia sin donante: `hume_corpus_consistent` +
-- `no_source_regress` lo muestran consistente. Es un PRECIO, no una contradicción.

-- ============================================================
-- 131. TEOREMA MAESTRO v3.16: ZAB1 en lugar de ZAB (ZABMin para el primer fundamento)
-- ============================================================
structure Premises316 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) : Prop where
  p1 : M.AxA3
  p2 : M.AxA2 w0
  p3 : STPrem M w0 ST st
  p4 : GDG M w0
  p8 : Dichotomy M w0 Chancy Agential
  p9 : ChanceNeedsST M w0 ST Chancy
  zab1 : ZAB1 M w0
  pk : PracticalKnowledge2 M w0 K Agential
  priv : PrivativeTheory Good Bad
  ends : EndsPositive M w0 Good Wills
  p11 : LimitRequiresExternalDep M w0

-- El primer fundamento sólo necesita ZABMin (0 ax. salvo extensionalidad de P6).
theorem primitivesC_of_316 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (P : Premises316 M w0 ST st Chancy Agential K Good Bad Wills) :
    PrimitivesC M w0 ST st Chancy Agential :=
  match ase_exists M w0 ⟨⟨st, P.p3.2⟩, P.p2, P.p1⟩ with
  | ⟨x, hx⟩ => ⟨P.p1, P.p2, P.p3, P.p4, zabmin_uniqueNec M w0 P.zab1.1 ⟨st, P.p3.2⟩,
      zabmin_distDown M w0 P.zab1.1 x hx, zabmin_clarke M w0 P.zab1.1, P.p8, P.p9⟩

theorem supreme316_theorem (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (P : Premises316 M w0 ST st Chancy Agential K Good Bad Wills) :
    ∃ u, Profile314 M w0 ST Chancy Agential K Bad Wills u ∧
      ∀ v, Profile314 M w0 ST Chancy Agential K Bad Wills v → v = u := by
  cases first_ground_theorem_dn M w0 ST st Chancy Agential
      (primitivesC_of_316 M w0 ST st Chancy Agential K Good Bad Wills P) with
  | intro u hu =>
    have hU := necExC_of_necEx M w0 u hu.1.1
    have hS : SoleSource M w0 u := hu.1.2.2.2.2.2.2.1
    have hOm : Omnipotent M w0 u := (omnipotent_iff_modal M w0 u).mpr
      ⟨⟨hu.1.1.1, hS⟩, fun v hv =>
        ⟨P.zab1.1.1 u hU 1 v ⟨v, hv, rfl⟩, fun Y hNE hAll =>
          match P.zab1.2 u hU v hv Y hNE hAll with
          | ⟨⟨X, hX⟩, hall⟩ => ⟨X, hX, hall X hX⟩⟩⟩
    have hK : OmniscientC M K w0 u :=
      match hu.1.2.2.2.2.2.2.2.2.2 with
      | ⟨X, _, hXu, hAg, _⟩ => omniscientC_of_pk2 M w0 K Agential X u hAg ((hXu u).mpr rfl) hS P.pk
    exact ⟨u, ⟨⟨hu.1, hOm, hK, good_of_privative M w0 Good Bad Wills u P.priv P.ends
      (not_lacks_of_fg M w0 ST Chancy Agential u hu.1)⟩,
      noCap_of_fg M w0 ST Chancy Agential u hu.1 P.p11⟩, fun v hv => hu.2 v hv.1.1⟩

-- Consistencia en el modelo INFINITO MInfGround (valores no triviales).
theorem supreme316_consistent :
    Premises316 MInfGround (0 : Nat) ST_i (some 1) ChInf AgInf (KTruth MInfGround) GoodI BadI WillsTopI ∧
    ∃ z, Profile314 MInfGround (0 : Nat) ST_i ChInf AgInf (KTruth MInfGround) BadI WillsTopI z := by
  have P : Premises316 MInfGround (0 : Nat) ST_i (some 1) ChInf AgInf (KTruth MInfGround)
      GoodI BadI WillsTopI :=
    ⟨inf_primitives.p1, inf_primitives.p2, inf_primitives.p3, inf_primitives.p4, inf_primitives.p8,
     inf_primitives.p9, zab_to_zab1 _ _ inf_zab, pk2_truth _ _ _, privative_I, endsI_top, inf_P11⟩
  exact ⟨P, match supreme316_theorem _ _ _ _ _ _ _ _ _ _ P with | ⟨z, hz, _⟩ => ⟨z, hz⟩⟩

-- ============================================================
-- 132. PRECIO DE CADA PREMISA DE LOS PISOS 2–4 (qué acepta quien la niega)
-- ============================================================
-- (PK2) Negarla = un agente PRODUCE un efecto estructurado no trivial (p falla en algún
-- mundo accesible) SIN representarlo (clásico). Contramodelo: `s311_mut_PK2` (creador
-- ciego). Enlace con la base: la selección de p frente a ¬p queda como propensión no
-- representada ⇒ trilema §129 (PUENTE interpretativo, no teorema).
theorem pk2_price (M : Model) (w0 : M.W) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Ag : (M.D → Prop) → Prop) (h : ¬ PracticalKnowledge2 M w0 K Ag) :
    ∃ X x p, Ag X ∧ X x ∧ BringsAbout M w0 x p ∧ ¬ K w0 x p ∧ ∃ v, M.R w0 v ∧ ¬ p v :=
  match pk2_cost M w0 K Ag h with
  | ⟨X, x, p, hA, hX, hB, hK⟩ => ⟨X, x, p, hA, hX, hB, hK, match hB with
      | ⟨_, _, _, _, _, hv⟩ => hv⟩

-- (AsymDep) Negarla = un estado factible con mal SIN bien suficiente (mal primario, no
-- parasitario) o un bien imposible sin mal (clásico). Consecuencia: el valor del
-- malvado deja de estar acotado (`law_mut_no_asym`), y la lectura ESPEJO del mal
-- primario hace malo al ser mismo (0 ax.: `mirror_makes_being_bad`).
theorem asym_price (Feas : Nat → Nat → Prop) (h : ¬ AsymDep Feas) :
    (∃ g s, Feas g s ∧ g < s) ∨ ∃ g, ¬ Feas g 0 :=
  Classical.byContradiction fun hn => h ⟨fun g s hF => Nat.le_of_not_lt fun hlt => hn (Or.inl ⟨g, s, hF, hlt⟩),
    fun g => Classical.byContradiction fun hg => hn (Or.inr ⟨g, hg⟩)⟩

theorem mirror_makes_being_bad {W : Type} (Good Bad : (W → Prop) → Prop)
    (h : PrivativeTheory Bad Good) : Bad (fun _ => True) := h.top

-- (ZAB1) Negarla = un ser a se con frontera modal o un fundamento ausente/múltiple en la
-- etapa 0 ó 1 (clásico).
theorem zab1_price (M : Model) (w0 : M.W) (h : ¬ ZAB1 M w0) :
    (∃ x, M.NecExConstructive w0 x ∧ ∃ n v, Reach M n w0 v ∧ ¬ M.E v x) ∨
    (∃ x, M.NecExConstructive w0 x ∧ ∃ Y : M.D → Prop, (∃ y, Y y) ∧ (∀ y, Y y → M.Cont w0 y) ∧
      ¬ ((∃ X, M.G w0 X Y) ∧ ∀ X, M.G w0 X Y → ∀ z, X z ↔ z = x)) ∨
    (∃ x, M.NecExConstructive w0 x ∧ ∃ v, M.R w0 v ∧ ∃ Y : M.D → Prop, (∃ y, Y y) ∧
      (∀ y, Y y → M.Cont v y) ∧ ¬ ((∃ X, M.G v X Y) ∧ ∀ X, M.G v X Y → ∀ z, X z ↔ z = x)) :=
  Classical.byContradiction fun hn => h
    ⟨⟨fun x hx n v hr => Classical.byContradiction fun he => hn (Or.inl ⟨x, hx, n, v, hr, he⟩),
      fun x hx Y hNE hAll => Classical.byContradiction fun hb =>
        hn (Or.inr (Or.inl ⟨x, hx, Y, hNE, hAll, hb⟩))⟩,
     fun x hx v hv Y hNE hAll => Classical.byContradiction fun hb =>
        hn (Or.inr (Or.inr ⟨x, hx, v, hv, Y, hNE, hAll, hb⟩))⟩

-- Enlace con Erlangen: en el contramodelo de ZAB1 (MZMin) la BASE (R, E) es simétrica
-- por m0↔m1, a↔b, y la frontera "sólo hay fundamentos en m0" no es invariante (0 ax.).
def swWM : WM → WM | .m0 => .m1 | .m1 => .m0
def swDM : DM → DM | .u => .u | .a => .b | .b => .a

theorem zab1_boundary_arbitrary :
    (∀ w x, EM w x ↔ EM (swWM w) (swDM x)) ∧ ¬ ∀ w : WM, (w = .m0 ↔ swWM w = .m0) :=
  ⟨fun w x => by cases w <;> cases x <;> exact Iff.rfl,
   fun h => WM.noConfusion ((h .m0).mp rfl)⟩

-- (P11/NoCap) Negarla = Demiurgo con tope (`fg_mut_P11`), y el tope es frontera NO
-- invariante de la base sin tope (`demiurge_cap_arbitrary`, §111): enlace Erlangen.
-- (EndsPositive) Negarla = un agente SIN carencia que quiere una pura privación
-- (`ends_cost`); (PrivativeTheory) negarla = teoría espejo (`s311_mut_Priv`), que no
-- puede coexistir con la privativa (`law_symmetry_broken`) y hace malo al ser.
-- (Dichotomy) Negarla = trilema de la propensión ciega (§129).
theorem upper_floor_prices :
    type_of% pk2_price ∧ type_of% s311_mut_PK2 ∧ type_of% asym_price ∧
    type_of% (@mirror_makes_being_bad W3) ∧ type_of% law_mut_no_asym ∧ type_of% zab1_price ∧
    type_of% mzmin_sep ∧ type_of% zab1_boundary_arbitrary ∧ type_of% fg_mut_P11 ∧
    type_of% demiurge_cap_arbitrary ∧ type_of% ends_cost ∧ type_of% s311_mut_Ends ∧
    type_of% s311_mut_Priv ∧ type_of% (@law_symmetry_broken W3) ∧ type_of% blind_propensity_trilemma ∧
    type_of% dichotomy_countermodel :=
  ⟨pk2_price, s311_mut_PK2, asym_price, mirror_makes_being_bad, law_mut_no_asym, zab1_price,
   mzmin_sep, zab1_boundary_arbitrary, fg_mut_P11, demiurge_cap_arbitrary, ends_cost, s311_mut_Ends,
   s311_mut_Priv, law_symmetry_broken, blind_propensity_trilemma, dichotomy_countermodel⟩

-- ============================================================
-- 133. EMPATE DE SELECCIÓN (equal_footing): IRREDUCIBLE — zona barata restante
-- ============================================================
-- Recíproca de `selector_breaks_tie`: si el posterior mejora con priors iguales, la
-- verosimilitud DEBE diferir (0 ax.). Sin una premisa de selección (s/t ≠ c/N) el orden
-- posterior es el previo (`equal_footing`). Con la medida uniforme como default
-- (§129) ambas hipótesis reciben la misma verosimilitud de legaliformidad: el empate
-- NO se rompe dentro de F*+. HONESTIDAD: es la zona BARATA restante.
theorem selector_necessary (p q s t c N : Nat)
    (h : FracLt (PostOdds p q c N) (PostOdds p q s t)) : c * t < s * N := by
  have h' : p * c * (q * t) < p * s * (q * N) := h
  rw [mul4_comm p c q t, mul4_comm p s q N] at h'
  exact Nat.lt_of_mul_lt_mul_left h'

theorem tie_irreducible (p1 q1 p2 q2 c N : Nat) (hc : 0 < c) (hN : 0 < N) :
    (FracLe (PostOdds p1 q1 c N) (PostOdds p2 q2 c N) ↔ FracLe (p1, q1) (p2, q2)) ∧
    ¬ FracLt (PostOdds p1 q1 c N) (PostOdds p1 q1 c N) :=
  ⟨equal_footing p1 q1 p2 q2 c N hc hN, fun h =>
    Nat.lt_irrefl _ (selector_necessary p1 q1 c N c N h)⟩

-- ============================================================
-- 134. RENUNCIAS y TEOREMA DEL ABISMO v3.16 (forma "Bell")
-- ============================================================
-- R1 regreso sin donante: ¬WF, un conjunto sin fuente, y Patchwork causal violado.
def RenunciaRegreso (M : Model) (w0 : M.W) : Prop :=
  ¬ WellFounded (inducedSG M w0) ∧
  (∃ S : M.D → Prop, (∃ x, S x) ∧ ¬ ∃ x, SourceIn M w0 S x) ∧
  ∀ r : M.D → M.D → Prop, (∀ x y, inducedSG M w0 x y → r x y) → ¬ CausalPatchwork r

-- R2 exención individual: un físico contingente sin explicación física local.
def RenunciaExencion (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) : Prop :=
  ∃ y, ST w0 y ∧ M.Cont w0 y ∧ ¬ ∃ X, M.G w0 X (fun z => z = y) ∧ ∃ x, X x ∧ ST w0 x

-- R3 vaciamiento de Hempel: todo necesario falla todo criterio físico.
def HempelVacuity (M : Model) (w0 : M.W) : Prop :=
  ∀ o, M.NecEx w0 o → ∀ Struct, ¬ PhysCrit M w0 Struct o

theorem hempel_vacuity_holds (M : Model) (w0 : M.W) : HempelVacuity M w0 :=
  fun o hN S => oppy_physical_vacuous M w0 o hN S

theorem regreso_of_notwf (M : Model) (w0 : M.W) (h : ¬ WellFounded (inducedSG M w0)) :
    RenunciaRegreso M w0 :=
  ⟨h, Classical.byContradiction fun hn => h ((wf_iff_source M w0).mpr fun S hS =>
      Classical.byContradiction fun hx => hn ⟨S, hS, hx⟩),
   fun r hSub hP => h (patchwork_gives_wf M w0 r hP hSub)⟩

theorem brute_two_renuncias (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hSC : STCont M w0 ST) (hst : ST w0 st) : RenunciaRegreso M w0 ∨ RenunciaExencion M w0 ST :=
  match carroll_two_abysses M w0 ST st hSC hst with
  | Or.inl ⟨hN, _⟩ => Or.inl (regreso_of_notwf M w0 hN)
  | Or.inr e => Or.inr e

theorem abyss_theorem_v316 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (Req : (M.D → Prop) → Prop) (Evid : M.D → Prop)
    (hPZ : PluralZAB M w0 Req) (hVer : Veridical M w0 Req) :
    (∃ u, Profile314 M w0 ST Chancy Agential K Bad Wills u ∧
        ∀ v, Profile314 M w0 ST Chancy Agential K Bad Wills v → v = u) ∨
    ¬ M.AxA3 ∨
    (¬ M.AxA2 w0 ∧ (∀ b, M.Cont w0 b → ¬ Warranted M w0 Req Evid b) ∧
        (PluralZABG M w0 → ∀ Y, ContPlural M w0 Y → ¬ ∃ X, M.G w0 X Y) ∧
        (STCont M w0 ST → ST w0 st → RenunciaRegreso M w0 ∨ RenunciaExencion M w0 ST)) ∨
    (¬ STPrem M w0 ST st ∧ HempelVacuity M w0) ∨
    ¬ GDG M w0 ∨
    ¬ ChanceNeedsST M w0 ST Chancy ∨
    ¬ ZAB1 M w0 ∨
    (¬ Dichotomy M w0 Chancy Agential ∧ ∃ X, M.IndeterministicPower w0 X (M.Cont w0) ∧
        (∀ u, X u → M.NecEx w0 u) ∧ ¬ Chancy X) ∨
    ¬ PracticalKnowledge2 M w0 K Agential ∨
    (¬ PrivativeTheory Good Bad ∧ ∀ Feas, LawSymmetry Feas → ¬ AsymDep Feas) ∨
    ¬ EndsPositive M w0 Good Wills ∨
    ¬ LimitRequiresExternalDep M w0 := by
  cases Classical.em M.AxA3 with
  | inr h => exact Or.inr (Or.inl h)
  | inl h3 =>
  cases Classical.em (M.AxA2 w0) with
  | inr h => exact Or.inr (Or.inr (Or.inl ⟨h, fun b hb hW =>
      carroll_self_undermining M w0 Req Evid b ((parity_iff_pluralZAB M w0 Req).mpr hPZ) hVer hb hW h,
      fun hZ => pluralZABG_brute_nihilism M w0 hZ h, fun hSC hst => brute_two_renuncias M w0 ST st hSC hst⟩))
  | inl h2 =>
  cases Classical.em (STPrem M w0 ST st) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hempel_vacuity_holds M w0⟩)))
  | inl hST =>
  cases Classical.em (GDG M w0) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  | inl hG =>
  cases Classical.em (ChanceNeedsST M w0 ST Chancy) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  | inl hCh =>
  cases Classical.em (ZAB1 M w0) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  | inl hZ =>
  cases Classical.em (Dichotomy M w0 Chancy Agential) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h, ground_power_not_chancy M w0 ST st Chancy h2 h3 hST hCh⟩)))))))
  | inl hD =>
  cases Classical.em (PracticalKnowledge2 M w0 K Agential) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  | inl hK =>
  cases Classical.em (PrivativeTheory Good Bad) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h, fun Feas hS hA => law_symmetry_retracts Feas hA hS⟩)))))))))
  | inl hP =>
  cases Classical.em (EndsPositive M w0 Good Wills) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h))))))))))
  | inl hE =>
  cases Classical.em (LimitRequiresExternalDep M w0) with
  | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr h))))))))))
  | inl hL => exact Or.inl (supreme316_theorem M w0 ST st Chancy Agential K Good Bad Wills
      ⟨h3, h2, hST, hG, hD, hCh, hZ, hK, hP, hE, hL⟩)

-- EXHAUSTIVIDAD (respecto de NUESTRA lista de premisas): es el propio teorema. Cada
-- contramodelo conocido cae en una renuncia, y CADA renuncia es satisfacible (no hay
-- jaque mate: ninguna salida es inconsistente).
theorem known_countermodels_v316 :
    (¬ M_Carroll_Local.AxA2 .w0 ∧ RenunciaRegreso M_Carroll_Local .w0) ∧
    RenunciaExencion M_BruteWF .w0 ST_all ∧
    (¬ STPrem M3 .w0 ST_m3 .u ∧ HempelVacuity M3 .w0) ∧
    ¬ ZAB1 MZMin .m0 ∧
    ¬ Dichotomy M3 .w0 (fun _ => False) (fun _ => False) ∧
    ¬ PracticalKnowledge2 M3 .w0 (fun _ _ _ => False) AgM3 ∧
    ¬ PrivativeTheory GoodM BadM ∧
    ¬ EndsPositive M3 .w0 GoodP WillsBadP ∧
    ¬ LimitRequiresExternalDep M3 .w0 ∧
    (LawSymmetry (fun _ _ => True) ∧ ¬ AsymDep (fun _ _ => True)) :=
  ⟨⟨carroll_local_consistent.2.2.2.1, regreso_of_notwf _ _ carroll_local_not_wellfounded⟩,
   ⟨(0 : Nat), trivial, ⟨trivial, .w1, trivial, fun h => h⟩, fun ⟨_, h, _⟩ => h⟩,
   ⟨oppy_corpus_consistent.2.2, hempel_vacuity_holds _ _⟩,
   mzmin_sep.2.1,
   dichotomy_countermodel.1,
   s311_mut_PK2.2.2.2.2.2.2.2.1,
   s311_mut_Priv.2.2.2.2.2.2.2.2.1,
   s311_mut_Ends.2.2.2.2.2.2.2.2.2.1,
   fg_mut_P11.2.2.1,
   ⟨law_symmetry_consistent, law_mut_no_asym.1⟩⟩

-- ============================================================
-- 135. HOJA "BELL" v3.16: renuncia y PRECIO por piso
-- ============================================================
--  Piso / premisa      | Renuncia de quien la niega                      | Precio (teorema)                  | ¿Barata?
--  base: A2 + WF       | regreso sin donante, ¬Patchwork causal          | RenunciaRegreso, no_source_regress| no barata, pero CONSISTENTE (Hume/Cleanthes)
--  base: LocalPSR      | exención individual                             | exemption_double_break (Erlangen) | barata en modelos RÍGIDOS
--  base: A2 (epist.)   | colapso de garantía / Safety                    | carroll_self_undermining, externist_collapse | no barata si se acepta PluralZAB
--  base: STPrem        | vaciamiento de Hempel de "físico"               | oppy_physical_vacuous, hempel_dilemma | barata si se acepta "físico" como etiqueta
--  piso 2: Dichotomy   | propensión: caos uniforme / parámetro arbitrario / selección por V | blind_propensity_trilemma | tercer cuerno trivial en forma mínima
--  piso 2: ZAB1/ZABMin | frontera no invariante                          | zab1_price, zab1_boundary_arbitrary | barata en modelos rígidos
--  piso 2: P11         | Demiurgo con tope (no invariante)               | fg_mut_P11, demiurge_cap_arbitrary | barata en modelos rígidos
--  piso 3: PK2         | efecto estructurado no representado             | pk2_price (enlace al trilema: PUENTE) | semibarata
--  piso 4: AsymDep     | mal primario no parasitario                     | asym_price, law_mut_no_asym       | barata (Law no la afirma ni la niega)
--  piso 4: Privative   | teoría espejo: el ser es malo                   | mirror_makes_being_bad, law_symmetry_broken | alta
--  piso 4: EndsPositive| agente sin carencia que quiere una privación    | ends_cost                         | semibarata
--  selección           | empate de verosimilitud                         | tie_irreducible, selector_necessary | BARATA: irreducible en F*+
-- SALIDAS QUE SIGUEN BARATAS: (i) el empate de selección (equal_footing); (ii) toda
-- frontera arbitraria en un modelo RÍGIDO (la invariancia por automorfismos es
-- trivial); (iii) "físico" como pura etiqueta; (iv) negar AsymDep; (v) el tercer
-- cuerno mínimo de la propensión. Ninguna renuncia es inconsistente.
theorem bell_sheet_v316 :
    type_of% abyss_theorem_v316 ∧ type_of% known_countermodels_v316 ∧
    type_of% upper_floor_prices ∧ type_of% tie_irreducible ∧ type_of% selector_necessary ∧
    type_of% hempel_dilemma ∧ type_of% oppy_label_only ∧ type_of% blind_propensity_trilemma ∧
    type_of% uniform_lawlike ∧ type_of% no_source_regress ∧ type_of% wf_iff_source ∧
    type_of% supreme316_theorem :=
  ⟨abyss_theorem_v316, known_countermodels_v316, upper_floor_prices, tie_irreducible,
   selector_necessary, hempel_dilemma, oppy_label_only, blind_propensity_trilemma, uniform_lawlike,
   no_source_regress, wf_iff_source, supreme316_theorem⟩

-- ============================================================
-- 136. CONSISTENCIA y MUTANTES v3.16
-- ============================================================
theorem abyss_consistent_v316 : type_of% supreme316_consistent ∧ type_of% abyss_consistent_v315 :=
  ⟨supreme316_consistent, abyss_consistent_v315⟩

theorem abyss_mutants_v316 :
    type_of% hempel_mutant ∧ type_of% propensity_mutants ∧ type_of% source_mutant ∧
    type_of% srcreg_mutant ∧ type_of% mzmin_sep ∧ type_of% abyss_mutants_v315 :=
  ⟨hempel_mutant, propensity_mutants, source_mutant, srcreg_mutant, mzmin_sep, abyss_mutants_v315⟩

-- ============================================================
-- 137. ESTADO DEL ARTE: críticos verificados y su PRECIO en F*+ (Ivan t3424u)
-- ============================================================
-- Cada objeción se mapea a un teorema/contramodelo YA probado o nuevo aquí. Las
-- que no se dejan formalizar en este lenguaje se declaran FUERA DE ALCANCE en
-- ABSTRACT_v3_16.md. Nada aquí refuta a ningún autor: se fija qué paga F*+.

-- (a) Dasgupta (Noûs 2016): hechos AUTÓNOMOS no aptos para fundamento.
-- Exigencia "Y necesita fundamento salvo que contenga algo autónomo".
def AutReq (M : Model) (Aut : M.D → Prop) : (M.D → Prop) → Prop :=
  fun Y => ¬ ∃ z, Y z ∧ Aut z

-- Precio: si algún hecho CONTINGENTE es autónomo (y otro contingente no lo es),
-- la exigencia corta la jerarquía de pluralidades: ¬PluralZAB.
theorem dasgupta_contingent_autonomy_price (M : Model) (w0 : M.W) (Aut : M.D → Prop)
    (a y : M.D) (ha : M.Cont w0 a) (hAut : Aut a) (hy : M.Cont w0 y) (hny : ¬ Aut y) :
    ¬ PluralZAB M w0 (AutReq M Aut) := fun hZ =>
  ((hZ (fun z => z = y) (fun z => z = y ∨ z = a) ⟨⟨y, rfl⟩, fun z e => by rw [e]; exact hy⟩
    ⟨⟨y, Or.inl rfl⟩, fun z h => match h with
      | Or.inl e => by rw [e]; exact hy
      | Or.inr e => by rw [e]; exact ha⟩
    (fun _ h => Or.inl h)).mp (fun ⟨z, hz, hAz⟩ => by rw [hz] at hAz; exact hny hAz))
    ⟨a, Or.inr rfl, hAut⟩

-- Mutante: si la autonomía se limita a lo NO contingente (verdades esenciales),
-- PluralZAB se cumple: la autonomía dasguptiana no cuesta nada en ese régimen.
theorem dasgupta_necessary_autonomy_ok (M : Model) (w0 : M.W) (Aut : M.D → Prop)
    (hN : ∀ z, Aut z → ¬ M.Cont w0 z) : PluralZAB M w0 (AutReq M Aut) :=
  fun _ _ hY hY' _ =>
    ⟨fun _ ⟨z, hz, hAz⟩ => hN z hAz (hY'.2 z hz), fun _ ⟨z, hz, hAz⟩ => hN z hAz (hY.2 z hz)⟩

-- (b) Schmid & Mullins (Religious Studies 2022), argumento de la soledad:
-- concesión explícita. En F*+ el conocimiento del fundamento es relativo a mundo
-- (KTruth) y por tanto CONTINGENTE; F*+ no asume simplicidad divina.
theorem knowledge_is_contingent :
    KTruth M3 .w0 .u (fun w => E3 w .a) ∧ ¬ KTruth M3 .w2 .u (fun w => E3 w .a) :=
  ⟨trivial, fun h => h⟩

-- (c) Hoja de mapeo (conjunción de enunciados ya probados).
--  Benzmüller–Woltzenlogel Paleo / Sobel: colapso modal  -> theorem2a (precio: enlace indeterminista)
--  Schmid IJPR 2021: colapso evitado sii enlace indeterminista -> ground_power_not_chancy
--  Schmid Philosophia 2022: colapso providencial         -> selection_not_knowledge (PK2 es PREMISA)
--  Bliss 2013: regreso no vicioso                         -> hume_corpus_consistent, srcreg_mutant
--  Schmid–Malpass 2023: actualismo ramificado             -> patchwork_gives_wf (Patchwork es PREMISA)
--  Koons–Pruss 2020 vs neo-humeanos                       -> restriction_breaks_parity, externist_mutant
--  Oberle (Dialogue 2022): fundamento no orden estricto   -> self_ground_collapse (precio de ¬A3)
--  Dasgupta 2016: autonomía                               -> dasgupta_contingent_autonomy_price
theorem state_of_art_sheet :
    type_of% @Model.theorem2a_no_necessitating_grounding ∧ type_of% ground_power_not_chancy ∧
    type_of% selection_not_knowledge ∧ type_of% hume_corpus_consistent ∧
    type_of% srcreg_mutant ∧ type_of% patchwork_gives_wf ∧
    type_of% restriction_breaks_parity ∧ type_of% externist_mutant ∧
    type_of% self_ground_collapse ∧ type_of% dasgupta_contingent_autonomy_price ∧
    type_of% dasgupta_necessary_autonomy_ok ∧ type_of% knowledge_is_contingent :=
  ⟨Model.theorem2a_no_necessitating_grounding, ground_power_not_chancy, selection_not_knowledge,
   hume_corpus_consistent, srcreg_mutant, patchwork_gives_wf, restriction_breaks_parity,
   externist_mutant, self_ground_collapse, dasgupta_contingent_autonomy_price,
   dasgupta_necessary_autonomy_ok, knowledge_is_contingent⟩

-- ============================================================
-- 138. TABLA `#print axioms` v3.16 (Lean 4.36.0, teoremas de §128–§137)
-- ============================================================
--   oppy_physical_vacuous                    CONSTRUCTIVO (0 axiomas)
--   hempel_dilemma                           CLÁSICO (propext, Classical.choice, Quot.sound)
--   oppy_label_only                          CONSTRUCTIVO (0 axiomas)
--   hempel_mutant                            CONSTRUCTIVO (0 axiomas)
--   uniform_of_inv                           CONSTRUCTIVO (0 axiomas)
--   uniform_lawlike                          SIN ELECCIÓN (propext, Quot.sound)
--   blind_propensity_trilemma                CLÁSICO (propext, Classical.choice, Quot.sound)
--   propensity_mutants                       CONSTRUCTIVO (0 axiomas)
--   no_source_chain                          CONSTRUCTIVO (0 axiomas)
--   no_source_regress                        SIN ELECCIÓN (propext)
--   wf_iff_minimal                           CLÁSICO (propext, Classical.choice, Quot.sound)
--   wf_iff_source                            CLÁSICO (propext, Classical.choice, Quot.sound)
--   source_mutant                            CONSTRUCTIVO (0 axiomas)
--   srcreg_not_wf                            CONSTRUCTIVO (0 axiomas)
--   srcreg_mutant                            CONSTRUCTIVO (0 axiomas)
--   primitivesC_of_316                       SIN ELECCIÓN (propext, Quot.sound)
--   supreme316_theorem                       SIN ELECCIÓN (propext, Quot.sound)
--   supreme316_consistent                    SIN ELECCIÓN (propext, Quot.sound)
--   pk2_price                                CLÁSICO (propext, Classical.choice, Quot.sound)
--   asym_price                               CLÁSICO (propext, Classical.choice, Quot.sound)
--   mirror_makes_being_bad                   CONSTRUCTIVO (0 axiomas)
--   zab1_price                               CLÁSICO (propext, Classical.choice, Quot.sound)
--   zab1_boundary_arbitrary                  SIN ELECCIÓN (propext)
--   upper_floor_prices                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   selector_necessary                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   tie_irreducible                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   hempel_vacuity_holds                     CONSTRUCTIVO (0 axiomas)
--   regreso_of_notwf                         CLÁSICO (propext, Classical.choice, Quot.sound)
--   brute_two_renuncias                      CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_theorem_v316                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   known_countermodels_v316                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   bell_sheet_v316                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_consistent_v316                    SIN ELECCIÓN (propext, Quot.sound)
--   abyss_mutants_v316                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   dasgupta_contingent_autonomy_price       CONSTRUCTIVO (0 axiomas)
--   dasgupta_necessary_autonomy_ok           CONSTRUCTIVO (0 axiomas)
--   knowledge_is_contingent                  CONSTRUCTIVO (0 axiomas)
--   state_of_art_sheet                       CLÁSICO (propext, Classical.choice, Quot.sound)
-- Ningún axioma propio; ningún sorry.

-- ============================================================
-- 139. EMPATE DE SELECCIÓN (1): el PORTADOR del selector (Ivan t3426u/t3429u)
-- ============================================================
-- `tie_irreducible` sigue en pie: en VEROSIMILITUD el empate no se rompe sin premisa
-- de selección. Lo que sí cambia es DÓNDE vive el selector. Todo portador de un poder
-- sobre la TOTALIDAD contingente es no físico y constructivamente necesario (A3 +
-- STPrem). 0 ax.
theorem total_selector_nonphysical (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (h3 : M.AxA3) (hST : STPrem M w0 ST st) (X : M.D → Prop) (hG : M.G w0 X (M.Cont w0)) :
    ∀ x, X x → ¬ ST w0 x ∧ M.NecExConstructive w0 x := fun x hx =>
  have hA := h3 w0 X (M.Cont w0) hG
  have hE : M.E w0 x := hA.2.1 x hx
  ⟨fun hS => hA.2.2.2 x hx (st_implies_cont_derived M w0 ST st hST.1 hST.2 x hS),
   ⟨hE, fun v hv hn => hA.2.2.2 x hx ⟨hE, v, hv, hn⟩⟩⟩

-- ...y no es azar si el azar exige portador físico (nChance, Papineau). 0 ax.
theorem total_selector_not_chance (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (h3 : M.AxA3) (hST : STPrem M w0 ST st)
    (hCh : ChanceNeedsST M w0 ST Chancy) (X : M.D → Prop) (hG : M.G w0 X (M.Cont w0)) :
    ¬ Chancy X := fun hC =>
  match hCh X hC with
  | ⟨x, hx, hS⟩ => (total_selector_nonphysical M w0 ST st h3 hST X hG x hx).1 hS

-- ASIMETRÍA (0 ax.): con el naturalismo metafísico de Oppy (`natExhausts`, §121), A3 y
-- STPrem, la selección de QUÉ totalidad contingente se da NO TIENE PORTADOR alguno.
-- El teísta la pone en el fundamento (`theist_selector_borne`); el naturalista, en nada.
theorem naturalist_selector_no_bearer (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (O : OppyCorpus M w0 ST) (h3 : M.AxA3) (hST : STPrem M w0 ST st) :
    ¬ ∃ X, M.G w0 X (M.Cont w0) := fun ⟨X, hG⟩ =>
  match (h3 w0 X _ hG).1 with
  | ⟨x, hx⟩ => (total_selector_nonphysical M w0 ST st h3 hST X hG x hx).1 (O.natExhausts X _ hG x hx)

theorem theist_selector_borne :
    ∃ z, Profile314 MInfGround (0 : Nat) ST_i ChInf AgInf (KTruth MInfGround) BadI WillsTopI z :=
  supreme316_consistent.2

-- En el modelo de Carroll (consistente) la totalidad no tiene fundamento: selector sin portador.
theorem naturalist_selector_bearerless :
    ¬ ∃ X, M_Carroll_Local.G .w0 X (M_Carroll_Local.Cont .w0) := fun ⟨_, hG⟩ =>
  match hG.2 with
  | ⟨l, _, hl, _⟩ => Nat.not_succ_le_self (listSum l)
      (mem_le_listSum l (listSum l + 1) ((hl (listSum l + 1)).mp (carroll_all_cont _)))

-- MUTANTE (muere por STPrem): con "físico" como etiqueta del fundamento (M3, ST_m3) el
-- selector SÍ tiene portador y es "físico".
theorem bearer_mutant :
    M3.G .w0 (fun x => x = .u) (M3.Cont .w0) ∧ ST_m3 .w0 .u ∧ ¬ STPrem M3 .w0 ST_m3 .u :=
  ⟨⟨fun _ => Iff.rfl, ⟨.a, m3_cont_a⟩, fun y hy => ⟨hy.1, fun e => by
      subst e; match hy.2 with | ⟨v, _, hn⟩ => cases v <;> exact hn trivial⟩⟩,
   rfl, oppy_corpus_consistent.2.2⟩

-- ============================================================
-- 140. EMPATE DE SELECCIÓN (2): selección = selección FUNCIONAL; pinza uniforme/sesgo
-- ============================================================
def FunctionalSelection (p : Nat → Nat) (N : Nat) : Prop :=
  ∃ V : Nat → Prop, SelectsByValue p V N ∧ (∃ i, i < N ∧ V i) ∧ ∃ j, j < N ∧ ¬ V j

-- Seleccionar por V (con testigos) excluye la uniformidad (0 ax.).
theorem selection_not_uniform (p : Nat → Nat) (V : Nat → Prop) (N i j : Nat) (hi : i < N)
    (hj : j < N) (hV : V i) (hnV : ¬ V j) (hS : SelectsByValue p V N) :
    ¬ ∀ k, k < N → p k = p 0 := fun hU => by
  have h := hS i j hi hj hV hnV
  rw [hU i hi, hU j hj] at h
  exact Nat.lt_irrefl _ h

-- ...y la invariancia (Erlangen): todo selector útil es un parámetro NO invariante.
theorem selection_not_inv (p : Nat → Nat) (V : Nat → Prop) (N i j : Nat) (hi : i < N)
    (hj : j < N) (hV : V i) (hnV : ¬ V j) (hS : SelectsByValue p V N) : ¬ InvPerm p N :=
  fun hI => selection_not_uniform p V N i j hi hj hV hnV hS (fun k hk => uniform_of_inv p N hI k hk)

-- CLASIFICACIÓN (clásica): no uniforme ⇔ selección funcional. El "tercer cuerno
-- mínimo" NO es una tercera cosa: es exactamente la selección funcional.
theorem nonuniform_iff_functional (p : Nat → Nat) (N : Nat) :
    (¬ ∀ i, i < N → p i = p 0) ↔ FunctionalSelection p N :=
  ⟨fun h => match blind_propensity_trilemma p N with
    | Or.inl hu => (h hu).elim
    | Or.inr ⟨_, hV⟩ => hV,
   fun ⟨V, hS, ⟨i, hi, hVi⟩, j, hj, hVj⟩ => selection_not_uniform p V N i j hi hj hVi hVj hS⟩

-- PINZA DEL EMPATE (clásica): todo selector sobre mundos es (a) uniforme, y entonces la
-- masa legaliforme es < p0·2^(k+1-n) del total (caos: la inducción no tiene respaldo de
-- la medida), o (b) un parámetro no invariante que selecciona funcionalmente.
theorem tie_pincer (p : Nat → Nat) (N : Nat) (dec : Nat → Nat) (n k : Nat) (hk : k + 1 ≤ n)
    (hp : 0 < p 0) :
    ((∀ i, i < N → p i = p 0) ∧
      p 0 * (cntB (2 ^ n) (img dec (geomSum (k + 1))) * 2 ^ (n - (k + 1))) < p 0 * 2 ^ n) ∨
    (¬ InvPerm p N ∧ FunctionalSelection p N) :=
  match blind_propensity_trilemma p N with
  | Or.inl h => Or.inl ⟨h, uniform_lawlike dec n k (p 0) hk hp⟩
  | Or.inr ⟨hI, hV⟩ => Or.inr ⟨hI, hV⟩

-- TEOREMA DEL EMPATE v3.17 (clásico). Para el naturalista de Oppy con A3 y STPrem:
-- (i) el empate en verosimilitud es irreducible (`tie_irreducible`);
-- (ii) todo selector es uniforme (caos inductivo) o selección funcional no invariante;
-- (iii) en ambos casos el selector de la totalidad NO tiene portador (ni físico ni otro),
--      y si fuera azar violaría nChance.
-- El teísta paga la misma premisa de selección, pero su selector tiene portador.
-- HONESTIDAD: esto NO rompe el empate de verosimilitud; encarece QUEDARSE en él.
theorem tie_theorem_v317 (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (O : OppyCorpus M w0 ST) (h3 : M.AxA3) (hST : STPrem M w0 ST st)
    (p : Nat → Nat) (N : Nat) (dec : Nat → Nat) (n k : Nat) (hk : k + 1 ≤ n) (hp : 0 < p 0)
    (c Nn : Nat) (hc : 0 < c) (hN : 0 < Nn) :
    ¬ FracLt (PostOdds 1 1 c Nn) (PostOdds 1 1 c Nn) ∧
    (((∀ i, i < N → p i = p 0) ∧
      p 0 * (cntB (2 ^ n) (img dec (geomSum (k + 1))) * 2 ^ (n - (k + 1))) < p 0 * 2 ^ n) ∨
     (¬ InvPerm p N ∧ FunctionalSelection p N)) ∧
    ¬ ∃ X, M.G w0 X (M.Cont w0) :=
  ⟨(tie_irreducible 1 1 1 1 c Nn hc hN).2, tie_pincer p N dec n k hk hp,
   naturalist_selector_no_bearer M w0 ST st O h3 hST⟩

-- Sobreviviente CONSISTENTE: Carroll (sin portador), pBias (selección funcional
-- desnuda) y el empate exacto.
theorem tie_survivor :
    (¬ ∃ X, M_Carroll_Local.G .w0 X (M_Carroll_Local.Cont .w0)) ∧
    FunctionalSelection pBias 2 ∧ ¬ FracLt (PostOdds 1 1 1 2) (PostOdds 1 1 1 2) :=
  ⟨naturalist_selector_bearerless,
   ⟨fun x => x = 0, propensity_mutants.2.2, ⟨0, Nat.zero_lt_two, rfl⟩, ⟨1, Nat.one_lt_two, fun h => Nat.noConfusion h⟩⟩,
   (tie_irreducible 1 1 1 1 1 2 Nat.one_pos Nat.zero_lt_two).2⟩

-- ============================================================
-- 141. RIGIDEZ (Erlangen): qué cuesta postular un modelo rígido
-- ============================================================
-- Todo predicado es invariante ⇔ ningún automorfismo que fija w0 mueve un individuo (0 ax.).
theorem inv_all_iff_rigid (M : Model) (w0 : M.W) :
    (∀ P : M.D → Prop, InvD M w0 P) ↔ ∀ a : Aut M, a.fW w0 = w0 → ∀ x, a.fD x = x :=
  ⟨fun h a ha x => ((h (fun z => z = x)) a ha x).mp rfl,
   fun h P a ha x => by rw [h a ha x]⟩

-- Un predicado que separa dos gemelos (misma órbita) es ARBITRARIO y NO DEFINIBLE desde
-- la estructura: rigidizar exige un HECHO BRUTO (etiqueta no definible). 0 ax.
theorem rigidifier_not_definable (M : Model) (w0 : M.W) (a : Aut M) (ha : a.fW w0 = w0)
    (x : M.D) (P : M.D → Prop) (hx : P x) (hy : ¬ P (a.fD x)) :
    ArbitraryD M w0 P ∧ ∀ φ : DFml, ¬ ∀ z, φ.eval M w0 z ↔ P z :=
  ⟨fun hI => hy ((hI a ha x).mp hx),
   fun φ hφ => hy ((hφ _).mp ((definable_no_distinguish M w0 φ a ha x).mp ((hφ x).mpr hx)))⟩

-- En M3 hay gemelos contingentes (a, b): el modelo NO es rígido, y toda exención de a
-- es arbitraria y no definible (0 ax.).
theorem m3_twins_not_rigid :
    ¬ (∀ P : M3.D → Prop, InvD M3 .w0 P) ∧
    ArbitraryD M3 .w0 (fun x => x = .a) ∧ ∀ φ : DFml, ¬ ∀ z, φ.eval M3 .w0 z ↔ z = .a :=
  ⟨fun h => D3.noConfusion ((inv_all_iff_rigid M3 .w0).mp h autM3 rfl .a),
   rigidifier_not_definable M3 .w0 autM3 rfl .a (fun x => x = .a) rfl (fun h => D3.noConfusion h)⟩

-- Sobreviviente CONSISTENTE: MRig es rígido y en él toda frontera es invariante.
theorem rigid_survivor : ∀ P : Bool → Prop, InvD MRig () P := rigid_all_invariant

-- ============================================================
-- 142. "FÍSICO" COMO ETIQUETA: el naturalismo deja de excluir al teísmo
-- ============================================================
def GroundLabel (M : Model) : M.W → M.D → Prop := fun w x => ∃ X Y, M.G w X Y ∧ X x

-- Con la etiqueta, el naturalismo metafísico de Oppy es TRIVIAL en todo modelo (0 ax.).
theorem label_naturalism_trivial (M : Model) (w0 : M.W) : OppyCorpus M w0 (GroundLabel M) :=
  ⟨fun X Y hG _ hx => ⟨X, Y, hG, hx⟩⟩

-- ...incluido el modelo del perfil teísta completo (Profile314): el "naturalismo"
-- etiquetado es verdadero de un fundamento único, necesario, agencial, sin tope, que
-- no cumple NINGÚN criterio físico (clásico vía Profile314).
theorem label_naturalism_absorbs_theism :
    OppyCorpus MInfGround (0 : Nat) (GroundLabel MInfGround) ∧
    ∃ z, Profile314 MInfGround (0 : Nat) ST_i ChInf AgInf (KTruth MInfGround) BadI WillsTopI z ∧
      GroundLabel MInfGround (0 : Nat) z ∧ ∀ Struct, ¬ PhysCrit MInfGround (0 : Nat) Struct z :=
  ⟨label_naturalism_trivial _ _, match theist_selector_borne with
    | ⟨z, hz⟩ => match hz.1.1.2.2.2.2.2.2.2.2.2 with
      | ⟨X, hIP, hX, _⟩ => ⟨z, hz, ⟨X, _, hIP.1, (hX z).mpr rfl⟩,
          oppy_physical_vacuous MInfGround (0 : Nat) z hz.1.1.1⟩⟩

-- MUTANTE (muere por la etiqueta): con "físico" sustantivo (ST_a) el naturalismo de Oppy
-- FALLA en M3 (0 ax.).
theorem label_mutant : ¬ OppyCorpus M3 .w0 ST_a := fun O =>
  D3.noConfusion (O.natExhausts (fun x => x = .u) (fun y => y = .a)
    ⟨fun _ => Iff.rfl, ⟨.a, rfl⟩, fun y hy => by subst hy; exact ⟨trivial, fun h => D3.noConfusion h⟩⟩
    .u rfl)

-- ============================================================
-- 143. REGRESO SIN DONANTE y ACTUALISMO RAMIFICADO (¬Patchwork)
-- ============================================================
-- Del corpus de Hume (§119) se DERIVA, sin premisa nuestra, que ningún existente es
-- fuente originaria: toda existencia es prestada (0 ax.).
theorem hume_no_donor (M : Model) (w0 : M.W) (H : HumeCorpus M w0) :
    ∀ x, ¬ OriginatingSource M w0 x := fun x h =>
  match H.causalMaxim x ⟨h.1, H.mayNotBe x h.1⟩ with
  | ⟨y, hy, hE⟩ => h.2 ⟨y, hE, hy⟩

-- Negar Patchwork NO basta: el corpus de Hume fuerza ¬WF por sí solo; y negar
-- Patchwork causal es negar la separabilidad (Treatise 1.1.7.3, PUENTE §119).
theorem branching_price (M : Model) (w0 : M.W) (H : HumeCorpus M w0) (a : M.D) (ha : M.E w0 a) :
    ¬ WellFounded (inducedSG M w0) ∧
    (∀ r : M.D → M.D → Prop, (∀ x y, inducedSG M w0 x y → r x y) → ¬ CausalPatchwork r) ∧
    ∀ x, ¬ OriginatingSource M w0 x :=
  ⟨fun hWF => hume_wf_retracts M w0 H a ha hWF,
   fun r hSub hP => hume_separability_retracts M w0 H a ha r hP hSub, hume_no_donor M w0 H⟩

-- Igual para Carroll (§118): con un físico, WF ⇒ ⊥ aunque se niegue Patchwork (0 ax.).
theorem branching_alone_insufficient (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (C : CarrollCorpus M w0 ST) (hst : ST w0 st) : ¬ WellFounded (inducedSG M w0) :=
  fun hWF => carroll_wf_retracts M w0 ST st C hst hWF

-- Sobreviviente CONSISTENTE (Hume/Cleanthes, Bliss): M_Carroll_Local. Mutante: con una
-- fuente (M3) la existencia no es prestada (`source_mutant`).
theorem regress_survivor :
    HumeCorpus M_Carroll_Local .w0 ∧ ¬ WellFounded (inducedSG M_Carroll_Local .w0) ∧
    (∀ x, ¬ OriginatingSource M_Carroll_Local .w0 x) ∧ OriginatingSource M3 .w0 .u :=
  ⟨hume_corpus_consistent.1, hume_corpus_consistent.2.1,
   hume_no_donor _ _ hume_corpus_consistent.1, source_mutant.1⟩

-- ============================================================
-- 144. DASGUPTA: autonomía sólo necesaria ⇒ concede A2 y un fundamento necesario
-- ============================================================
def DasguptaRationalism (M : Model) (w0 : M.W) : Prop :=
  ∀ Y : M.D → Prop, ContPlural M w0 Y → ∃ X, M.G w0 X Y

-- Racionalismo metafísico (todo hecho sustantivo contingente tiene fundamento) + A1 + A3
-- ⇒ A2 y fundamento constructivamente necesario: deja de ser salida del piso base y la
-- disputa sube a los pisos 2–4 (0 ax.).
theorem dasgupta_concedes_ground (M : Model) (w0 : M.W) (hR : DasguptaRationalism M w0)
    (h1 : M.AxA1 w0) (h3 : M.AxA3) :
    M.AxA2 w0 ∧ ∃ X, M.G w0 X (M.Cont w0) ∧ (∃ u, X u) ∧ ∀ u, X u → M.NecExConstructive w0 u :=
  have h2 : M.AxA2 w0 := fun Y hne hall => hR Y ⟨hne, hall⟩
  match Model.theorem1a_constructive_ground M w0 ⟨h1, h2, h3⟩ with
  | ⟨X, hG, hu, hN, _⟩ => ⟨h2, X, hG, hu, hN⟩

-- Sobreviviente CONSISTENTE: M3 cumple el racionalismo y niega la Dicotomía (propensión
-- no agencial): el precio sube al piso 2.
theorem dasgupta_survivor :
    DasguptaRationalism M3 .w0 ∧ ¬ Dichotomy M3 .w0 (fun _ => False) (fun _ => False) :=
  ⟨fun Y hY => m3_core.A2 Y hY.1 hY.2, dichotomy_countermodel.1⟩

-- ============================================================
-- 145. ¬AsymDep: SIGUE BARATA (declaración honesta)
-- ============================================================
-- No se encontró tesis del corpus naturalista (§118–§125) que dependa de AsymDep: Law
-- no afirma la simetría (p. 373). Negarla es consistente y no retracta nada del corpus.
theorem asymdep_still_cheap :
    type_of% law_mut_no_asym ∧ LawSymmetry (fun _ _ => True) :=
  ⟨law_mut_no_asym, law_symmetry_consistent⟩

-- ============================================================
-- 146. META-TEOREMA: clasificación FINITA de las salidas (gramática Premises316)
-- ============================================================
inductive Exit317 where
  | a3 | a2 | stprem | gdg | dichotomy | chanceST | zab1 | pk2 | privative | ends | p11

def ExitHolds (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop) :
    Exit317 → Prop
  | .a3 => M.AxA3
  | .a2 => M.AxA2 w0
  | .stprem => STPrem M w0 ST st
  | .gdg => GDG M w0
  | .dichotomy => Dichotomy M w0 Chancy Agential
  | .chanceST => ChanceNeedsST M w0 ST Chancy
  | .zab1 => ZAB1 M w0
  | .pk2 => PracticalKnowledge2 M w0 K Agential
  | .privative => PrivativeTheory Good Bad
  | .ends => EndsPositive M w0 Good Wills
  | .p11 => LimitRequiresExternalDep M w0

-- EXHAUSTIVIDAD (clásica): si no hay perfil único, se niega AL MENOS UNA de las 11
-- premisas de la gramática. Toda salida es una de 11 renuncias.
theorem exits_finite_classification (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy Agential : (M.D → Prop) → Prop) (K : M.W → M.D → (M.W → Prop) → Prop)
    (Good Bad : (M.W → Prop) → Prop) (Wills : M.W → M.D → (M.W → Prop) → Prop)
    (hNo : ¬ ∃ u, Profile314 M w0 ST Chancy Agential K Bad Wills u ∧
      ∀ v, Profile314 M w0 ST Chancy Agential K Bad Wills v → v = u) :
    ∃ e : Exit317, ¬ ExitHolds M w0 ST st Chancy Agential K Good Bad Wills e :=
  Classical.byContradiction fun h =>
    have g : ∀ e, ExitHolds M w0 ST st Chancy Agential K Good Bad Wills e :=
      fun e => Classical.byContradiction fun hn => h ⟨e, hn⟩
    hNo (supreme316_theorem M w0 ST st Chancy Agential K Good Bad Wills
      ⟨g .a3, g .a2, g .stprem, g .gdg, g .dichotomy, g .chanceST, g .zab1, g .pk2,
       g .privative, g .ends, g .p11⟩)

-- INDEPENDENCIA: cada una de las 11 renuncias tiene un modelo consistente (ninguna
-- salida está cerrada). A3: fg_mut_A3; GDG: fg_mut_GDG; nChance:
-- agency_needs_chance_premise; las otras 8: known_countermodels_v316.
theorem each_exit_consistent :
    type_of% known_countermodels_v316 ∧ type_of% fg_mut_A3 ∧ type_of% fg_mut_GDG ∧
    type_of% agency_needs_chance_premise :=
  ⟨known_countermodels_v316, fg_mut_A3, fg_mut_GDG, agency_needs_chance_premise⟩

-- ============================================================
-- 147. TEOREMA DEL ABISMO v3.17 y HOJA "BELL" v3.17 (precio antes → después)
-- ============================================================
-- Salida (v3.16 barata)      | Precio v3.16                | Precio v3.17 (teorema)                         | Estado v3.17
-- empate de selección        | ninguno (irreducible)       | quedarse exige caos uniforme (inducción sin     | SUBE a media; IRREDUCIBLE en
--                            |                             | respaldo de medida) o selección funcional no    | verosimilitud (tie_irreducible);
--                            |                             | invariante SIN PORTADOR, que no es azar (nChance)| consistente (tie_survivor)
--                            |                             | (tie_theorem_v317, naturalist_selector_no_bearer)|
-- frontera en modelo rígido  | ninguno                     | rigidez ⇔ sin gemelos movibles; separar gemelos | SUBE a media (PUENTE: partículas
--                            |                             | = hecho bruto no definible (inv_all_iff_rigid,  | idénticas); MRig consistente;
--                            |                             | rigidifier_not_definable)                       | medida cero en Kolmogorov: NO logrado
-- "físico" como etiqueta     | vaciamiento de Hempel       | el naturalismo de Oppy se vuelve verdadero del  | SUBE a ALTA: retracta que el
--                            |                             | perfil teísta completo (label_naturalism_absorbs_theism) | naturalismo excluya al teísmo
-- tercer cuerno propensión   | trivial                     | no uniforme ⇔ selección funcional; sin portador | SUBE a media; que sea AGENCIA
--                            |                             | (nonuniform_iff_functional + §139)              | intencional sigue sin probarse
-- ¬Patchwork (ramificado)    | ¬recombinación causal       | no basta: corpus de Hume/Carroll fuerza ¬WF; y  | SUBE a media-alta (humeano:
--                            |                             | sin donante (branching_price, hume_no_donor)    | retracta separabilidad, PUENTE);
--                            |                             |                                                 | Schmid–Malpass: media, consistente
-- regreso sin donante        | consistente                 | la falta de donante se DERIVA del corpus de     | SUBE a media; consistente
--                            |                             | Hume (hume_no_donor), no de premisa nuestra     | (regress_survivor)
-- autonomía Dasgupta (nec.)  | ninguno                     | concede A2 + fundamento necesario; la disputa   | deja de ser salida del piso base;
--                            |                             | sube al piso 2 (dasgupta_concedes_ground)       | consistente en piso 2
-- ¬AsymDep                   | ninguno                     | sin cambio (asymdep_still_cheap)                | SIGUE BARATA
-- Ninguna renuncia es inconsistente (each_exit_consistent); toda salida es una de las 11
-- renuncias de la gramática (exits_finite_classification).
theorem bell_sheet_v317 :
    type_of% bell_sheet_v316 ∧ type_of% tie_theorem_v317 ∧ type_of% nonuniform_iff_functional ∧
    type_of% inv_all_iff_rigid ∧ type_of% rigidifier_not_definable ∧
    type_of% label_naturalism_absorbs_theism ∧ type_of% branching_price ∧
    type_of% branching_alone_insufficient ∧ type_of% hume_no_donor ∧
    type_of% dasgupta_concedes_ground ∧ type_of% asymdep_still_cheap :=
  ⟨bell_sheet_v316, tie_theorem_v317, nonuniform_iff_functional, inv_all_iff_rigid,
   rigidifier_not_definable, label_naturalism_absorbs_theism, branching_price,
   branching_alone_insufficient, hume_no_donor, dasgupta_concedes_ground, asymdep_still_cheap⟩

-- Abismo v3.17: forma "Bell" v3.16 + clasificación finita exhaustiva + independencia.
theorem abyss_theorem_v317 :
    type_of% abyss_theorem_v316 ∧ type_of% exits_finite_classification ∧
    type_of% each_exit_consistent ∧ type_of% bell_sheet_v317 :=
  ⟨abyss_theorem_v316, exits_finite_classification, each_exit_consistent, bell_sheet_v317⟩

-- ============================================================
-- 148. CONSISTENCIA y MUTANTES v3.17
-- ============================================================
theorem abyss_consistent_v317 :
    type_of% abyss_consistent_v316 ∧ type_of% tie_survivor ∧ type_of% rigid_survivor ∧
    type_of% regress_survivor ∧ type_of% dasgupta_survivor ∧ type_of% theist_selector_borne :=
  ⟨abyss_consistent_v316, tie_survivor, rigid_survivor, regress_survivor, dasgupta_survivor,
   theist_selector_borne⟩

theorem abyss_mutants_v317 :
    type_of% bearer_mutant ∧ type_of% m3_twins_not_rigid ∧ type_of% label_mutant ∧
    type_of% abyss_mutants_v316 :=
  ⟨bearer_mutant, m3_twins_not_rigid, label_mutant, abyss_mutants_v316⟩

-- ============================================================
-- 149. TABLA `#print axioms` v3.17 (Lean 4.36.0, teoremas de §139–§148)
-- ============================================================
--   total_selector_nonphysical               CONSTRUCTIVO (0 axiomas)
--   total_selector_not_chance                CONSTRUCTIVO (0 axiomas)
--   naturalist_selector_no_bearer            CONSTRUCTIVO (0 axiomas)
--   theist_selector_borne                    SIN ELECCIÓN (propext, Quot.sound)
--   naturalist_selector_bearerless           CONSTRUCTIVO (0 axiomas)
--   bearer_mutant                            CONSTRUCTIVO (0 axiomas)
--   selection_not_uniform                    CONSTRUCTIVO (0 axiomas)
--   selection_not_inv                        CONSTRUCTIVO (0 axiomas)
--   nonuniform_iff_functional                CLÁSICO (propext, Classical.choice, Quot.sound)
--   tie_pincer                               CLÁSICO (propext, Classical.choice, Quot.sound)
--   tie_theorem_v317                         CLÁSICO (propext, Classical.choice, Quot.sound)
--   tie_survivor                             CLÁSICO (propext, Classical.choice, Quot.sound)
--   inv_all_iff_rigid                        CONSTRUCTIVO (0 axiomas)
--   rigidifier_not_definable                 SIN ELECCIÓN (propext, Quot.sound)
--   m3_twins_not_rigid                       SIN ELECCIÓN (propext, Quot.sound)
--   rigid_survivor                           CONSTRUCTIVO (0 axiomas)
--   label_naturalism_trivial                 CONSTRUCTIVO (0 axiomas)
--   label_naturalism_absorbs_theism          SIN ELECCIÓN (propext, Quot.sound)
--   label_mutant                             CONSTRUCTIVO (0 axiomas)
--   hume_no_donor                            CONSTRUCTIVO (0 axiomas)
--   branching_price                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   branching_alone_insufficient             CONSTRUCTIVO (0 axiomas)
--   regress_survivor                         SIN ELECCIÓN (propext)
--   dasgupta_concedes_ground                 CONSTRUCTIVO (0 axiomas)
--   dasgupta_survivor                        CLÁSICO (propext, Classical.choice, Quot.sound)
--   asymdep_still_cheap                      CONSTRUCTIVO (0 axiomas)
--   exits_finite_classification              CLÁSICO (propext, Classical.choice, Quot.sound)
--   each_exit_consistent                     CLÁSICO (propext, Classical.choice, Quot.sound)
--   bell_sheet_v317                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_theorem_v317                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_consistent_v317                    CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_mutants_v317                       CLÁSICO (propext, Classical.choice, Quot.sound)
-- Ningún axioma propio; ningún sorry.

-- ============================================================
-- 150. INDUCCIÓN (Ivan t3430u): fiabilidad inductiva en el espacio de 2^n historias (§90)
-- ============================================================
-- PREMISA DECLARADA (puente): la medida relevante para la FIABILIDAD (en el sentido
-- externista de Goldman, "What Is Justified Belief?", 1979) es una medida OBJETIVA p
-- sobre las 2^n historias del modelo, no una credencia subjetiva. La regla inductiva
-- "proyecta la regularidad observada" acierta exactamente en las historias
-- legaliformes: las describibles por `dec` con < k+1 bits (§90). `dec` es un
-- parámetro: los resultados valen para TODO lenguaje de descripción (Goodman: el
-- predicado proyectable no se fija aquí; el teorema es uniforme en `dec`).
def wmass (p : Nat → Nat) : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, P => wmass p n P + (if P n then p n else 0)

def LawSet (dec : Nat → Nat) (k : Nat) : Nat → Bool := img dec (geomSum (k + 1))

-- Fiabilidad: masa total positiva y al menos la mitad de la masa en historias legaliformes.
def InductiveReliability (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) : Prop :=
  0 < wmass p (2 ^ n) (fun _ => true) ∧
  wmass p (2 ^ n) (fun _ => true) ≤ 2 * wmass p (2 ^ n) (LawSet dec k)

theorem wmass_split (p : Nat → Nat) (P : Nat → Bool) (N : Nat) :
    wmass p N (fun _ => true) = wmass p N P + wmass p N (fun i => !P i) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show wmass p N (fun _ => true) + (if true then p N else 0) =
      (wmass p N P + (if P N then p N else 0)) + (wmass p N (fun i => !P i) + (if !P N then p N else 0))
    rw [ih]; cases P N <;> simp <;> omega

theorem cnt_split (P : Nat → Bool) (N : Nat) : cntB N P + cntB N (fun i => !P i) = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show (cntB N P + (if P N then 1 else 0)) + (cntB N (fun i => !P i) + (if !P N then 1 else 0)) = N + 1
    cases P N <;> simp <;> omega

theorem wmass_ite (p : Nat → Nat) (P : Nat → Bool) (a b N : Nat)
    (h : ∀ i, i < N → p i = if P i then a else b) :
    wmass p N P = a * cntB N P ∧ wmass p N (fun i => !P i) = b * cntB N (fun i => !P i) := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih =>
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hN := h N (Nat.lt_succ_self N)
    show wmass p N P + (if P N then p N else 0) = a * (cntB N P + (if P N then 1 else 0)) ∧
      wmass p N (fun i => !P i) + (if !P N then p N else 0) =
        b * (cntB N (fun i => !P i) + (if !P N then 1 else 0))
    rw [ih'.1, ih'.2]
    cases hP : P N <;> rw [hP] at hN <;> simp [hN, Nat.mul_add]

theorem law_half (dec : Nat → Nat) (n k : Nat) (hk : k + 2 ≤ n) :
    cntB (2 ^ n) (LawSet dec k) * 2 < 2 ^ n := by
  have h1 := lawlike_fraction dec n k (Nat.le_of_succ_le hk)
  have h2 : 2 ≤ 2 ^ (n - (k + 1)) := by
    have : 2 ^ 1 ≤ 2 ^ (n - (k + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    exact this
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h2) h1

-- (i) MEDIDA UNIFORME ⇒ LA INDUCCIÓN FALLA (sin elección): casi toda historia es
-- incompresible.
theorem uniform_no_induction (p : Nat → Nat) (dec : Nat → Nat) (n k c : Nat) (hk : k + 2 ≤ n)
    (hu : ∀ i, i < 2 ^ n → p i = c) : ¬ InductiveReliability p dec n k := fun ⟨hT, hR⟩ => by
  have hfac : ∀ i, i < 2 ^ n → p i = if LawSet dec k i then c else c := fun i hi => by
    rw [hu i hi]; cases LawSet dec k i <;> rfl
  have hw := wmass_ite p (LawSet dec k) c c (2 ^ n) hfac
  have hs := wmass_split p (LawSet dec k) (2 ^ n)
  have hc := cnt_split (LawSet dec k) (2 ^ n)
  have hh := law_half dec n k hk
  rw [hs, hw.1, hw.2] at hT hR
  generalize cntB (2 ^ n) (LawSet dec k) = a at hT hR hc hh
  generalize cntB (2 ^ n) (fun i => !LawSet dec k i) = b at hT hR hc
  have hc0 : 0 < c := by
    cases c with
    | zero => simp at hT
    | succ c => exact Nat.succ_pos c
  have hlt : a < b := by omega
  have : c * a < c * b := Nat.mul_lt_mul_of_pos_left hlt hc0
  omega

-- (ii) Fiabilidad ⇒ medida NO uniforme y NO invariante (Erlangen).
theorem reliable_not_inv (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) (hk : k + 2 ≤ n)
    (hR : InductiveReliability p dec n k) : ¬ InvPerm p (2 ^ n) := fun hI =>
  uniform_no_induction p dec n k (p 0) hk (fun i hi => uniform_of_inv p (2 ^ n) hI i hi) hR

-- ============================================================
-- 151. SELECCIÓN CON CONTENIDO: V = legaliformidad, fijada SIN mirar p (corrige (a))
-- ============================================================
-- Árbitro (a): `nonuniform_iff_functional` (§140) es una tautología de umbral (V se
-- define desde p). Aquí V = LawSet dec k está fijado ANTES e independientemente de p.
-- InvL: p no distingue historias igualmente legaliformes (ningún parámetro arbitrario
-- dentro de una clase de V: invariancia bajo transposiciones que preservan V).
def InvL (p : Nat → Nat) (L : Nat → Bool) (N : Nat) : Prop :=
  ∀ i j x, i < N → j < N → x < N → L i = L j → p (swp i j x) = p x

theorem invL_eq (p : Nat → Nat) (L : Nat → Bool) (N : Nat) (h : InvL p L N) (i j : Nat)
    (hi : i < N) (hj : j < N) (hL : L i = L j) : p i = p j := by
  have e := h i j i hi hj hi hL
  have s : swp i j i = j := by unfold swp; simp
  rw [s] at e; exact e.symm

theorem wmass_pos (p : Nat → Nat) (P : Nat → Bool) (N : Nat) (h : 0 < wmass p N P) :
    ∃ i, i < N ∧ P i = true := by
  induction N with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ N ih =>
    cases hP : P N with
    | true => exact ⟨N, Nat.lt_succ_self N, hP⟩
    | false =>
      have h' : 0 < wmass p N P := by
        have : wmass p (N + 1) P = wmass p N P + (if P N then p N else 0) := rfl
        rw [this, hP] at h; simpa using h
      match ih h' with
      | ⟨i, hi, hPi⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, hPi⟩

theorem cnt_lt_exists (P : Nat → Bool) (N : Nat) (h : cntB N P < N) : ∃ j, j < N ∧ P j = false := by
  induction N with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ N ih =>
    cases hP : P N with
    | false => exact ⟨N, Nat.lt_succ_self N, hP⟩
    | true =>
      have h' : cntB N P < N := by
        have : cntB (N + 1) P = cntB N P + (if P N then 1 else 0) := rfl
        rw [this, hP] at h; simp at h; omega
      match ih h' with
      | ⟨j, hj, hPj⟩ => exact ⟨j, Nat.lt_succ_of_lt hj, hPj⟩

-- Fiabilidad + factorización por V ⇒ el peso de lo legaliforme es ESTRICTAMENTE mayor
-- (sin elección): la selección prefiere el ORDEN como tal.
theorem reliable_prefers_order (p : Nat → Nat) (dec : Nat → Nat) (n k a b : Nat) (hk : k + 2 ≤ n)
    (hfac : ∀ i, i < 2 ^ n → p i = if LawSet dec k i then a else b)
    (hR : InductiveReliability p dec n k) : b < a := by
  have hw := wmass_ite p (LawSet dec k) a b (2 ^ n) hfac
  have hs := wmass_split p (LawSet dec k) (2 ^ n)
  have hc := cnt_split (LawSet dec k) (2 ^ n)
  have hh := law_half dec n k hk
  have hT := hR.1; have hR2 := hR.2
  rw [hs, hw.1, hw.2] at hT hR2
  generalize cntB (2 ^ n) (LawSet dec k) = x at hT hR2 hc hh
  generalize cntB (2 ^ n) (fun i => !LawSet dec k i) = y at hT hR2 hc
  have hxy : x < y := by omega
  match Nat.lt_or_ge b a with
  | Or.inl h => exact h
  | Or.inr hab =>
    exfalso
    have h1 : a * x ≤ b * x := Nat.mul_le_mul_right x hab
    cases b with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha; simp at hT
    | succ b' =>
      have h2 : (b' + 1) * x < (b' + 1) * y := Nat.mul_lt_mul_of_pos_left hxy (Nat.succ_pos b')
      omega

-- TRICOTOMÍA CON CONTENIDO (clásica): toda medida inductivamente fiable es
-- (a) imposible si uniforme; (b) si no distingue historias igualmente legaliformes,
--     pesa ESTRICTAMENTE más lo legaliforme (selección por el orden, V independiente de p);
-- (c) si no, contiene un PARÁMETRO ARBITRARIO entre historias igualmente legaliformes
--     (anti-Erlangen / anti-ZAB: frontera no invariante).
theorem induction_selection_trichotomy (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) (hk : k + 2 ≤ n)
    (hR : InductiveReliability p dec n k) :
    ¬ InvPerm p (2 ^ n) ∧
    ((InvL p (LawSet dec k) (2 ^ n) ∧ ∃ i j, i < 2 ^ n ∧ j < 2 ^ n ∧ LawSet dec k i = true ∧
        LawSet dec k j = false ∧ p j < p i) ∨
     ¬ InvL p (LawSet dec k) (2 ^ n)) := by
  refine ⟨reliable_not_inv p dec n k hk hR, ?_⟩
  cases Classical.em (InvL p (LawSet dec k) (2 ^ n)) with
  | inr h => exact Or.inr h
  | inl hI =>
    refine Or.inl ⟨hI, ?_⟩
    have hL : 0 < wmass p (2 ^ n) (LawSet dec k) := by have := hR.1; have := hR.2; omega
    match wmass_pos p _ _ hL, cnt_lt_exists (LawSet dec k) (2 ^ n)
        (by have := law_half dec n k hk; omega) with
    | ⟨i0, hi0, hL0⟩, ⟨j0, hj0, hN0⟩ =>
      have hfac : ∀ i, i < 2 ^ n → p i = if LawSet dec k i then p i0 else p j0 := fun i hi => by
        cases hLi : LawSet dec k i with
        | true => exact invL_eq p _ _ hI i i0 hi hi0 (hLi.trans hL0.symm)
        | false => exact invL_eq p _ _ hI i j0 hi hj0 (hLi.trans hN0.symm)
      exact ⟨i0, j0, hi0, hj0, hL0, hN0, reliable_prefers_order p dec n k _ _ hk hfac hR⟩

-- ============================================================
-- 152. TRILEMA INDUCTIVO DEL NATURALISTA (objetivo de Ivan)
-- ============================================================
-- PUENTE declarado: una medida OBJETIVA sobre historias totales es una selección de la
-- totalidad contingente; su portador, si lo tiene, es un fundamento de Cont (§139).
-- Con A3 + STPrem (clásico): o (I) la inducción NO es fiable (escepticismo científico),
-- o (II) el selector es no invariante y SIN portador (contra nChance, Papineau), o
-- (III) tiene portador NO FÍSICO y constructivamente necesario.
theorem induction_trilemma (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (h3 : M.AxA3) (hST : STPrem M w0 ST st) (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat)
    (hk : k + 2 ≤ n) :
    ¬ InductiveReliability p dec n k ∨
    (¬ InvPerm p (2 ^ n) ∧ ¬ ∃ X, M.G w0 X (M.Cont w0)) ∨
    (¬ InvPerm p (2 ^ n) ∧ ∃ X, M.G w0 X (M.Cont w0) ∧
      ∀ x, X x → ¬ ST w0 x ∧ M.NecExConstructive w0 x) := by
  cases Classical.em (InductiveReliability p dec n k) with
  | inl hR =>
    cases Classical.em (∃ X, M.G w0 X (M.Cont w0)) with
    | inl hX =>
      match hX with
      | ⟨X, hG⟩ => exact Or.inr (Or.inr ⟨reliable_not_inv p dec n k hk hR, X, hG,
          total_selector_nonphysical M w0 ST st h3 hST X hG⟩)
    | inr hX => exact Or.inr (Or.inl ⟨reliable_not_inv p dec n k hk hR, hX⟩)
  | inr h => exact Or.inl h

-- Para el naturalista metafísico de Oppy (natExhausts) el cuerno (III) está cerrado:
-- inducción fiable ⇒ selector que prefiere el orden o es arbitrario, y SIN PORTADOR.
theorem induction_needs_borne_selector (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (O : OppyCorpus M w0 ST) (h3 : M.AxA3) (hST : STPrem M w0 ST st)
    (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) (hk : k + 2 ≤ n)
    (hR : InductiveReliability p dec n k) :
    ¬ InvPerm p (2 ^ n) ∧
    ((InvL p (LawSet dec k) (2 ^ n) ∧ ∃ i j, i < 2 ^ n ∧ j < 2 ^ n ∧ LawSet dec k i = true ∧
        LawSet dec k j = false ∧ p j < p i) ∨ ¬ InvL p (LawSet dec k) (2 ^ n)) ∧
    ¬ ∃ X, M.G w0 X (M.Cont w0) :=
  ⟨(induction_selection_trichotomy p dec n k hk hR).1, (induction_selection_trichotomy p dec n k hk hR).2,
   naturalist_selector_no_bearer M w0 ST st O h3 hST⟩

-- Fiabilidad externista (Goldman) = fiabilidad inductiva bajo la medida objetiva.
def ReliabilistWarrant (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) : Prop :=
  InductiveReliability p dec n k

-- Mutantes (n = 2, k = 0, dec ≡ 0: legaliforme = {0}): la medida sesgada al orden es
-- fiable; la uniforme no (muere por la premisa clave: el sesgo).
def pOrder : Nat → Nat := fun i => if i = 0 then 3 else 1
theorem induction_mutants :
    InductiveReliability pOrder (fun _ => 0) 2 0 ∧ ¬ InductiveReliability (fun _ => 1) (fun _ => 0) 2 0 :=
  ⟨by unfold InductiveReliability; decide, uniform_no_induction _ _ 2 0 1 (Nat.le_refl 2) (fun _ _ => rfl)⟩

-- Sobrevivientes CONSISTENTES: (I) el escéptico (Carroll + medida uniforme); (II) en el
-- modelo del regreso (M_Carroll_Local) la totalidad no tiene portador, de modo que una
-- inducción fiable exige selector sin portador (`naturalist_selector_bearerless`).
theorem induction_survivors :
    (¬ ∃ X, M_Carroll_Local.G .w0 X (M_Carroll_Local.Cont .w0)) ∧
    ¬ InductiveReliability (fun _ => 1) (fun _ => 0) 2 0 ∧ InductiveReliability pOrder (fun _ => 0) 2 0 :=
  ⟨naturalist_selector_bearerless, induction_mutants.2, induction_mutants.1⟩

-- ============================================================
-- 153. AsymDep DESDE FUERA: teoría FUNCIONAL del valor (teleosemántica)
-- ============================================================
-- Teoría (naturalista, Millikan 1984, Language, Thought, and Other Biological
-- Categories, MIT Press, doi:10.7551/mitpress/4124.001.0001: funciones propias):
-- un MAL es la frustración de una capacidad/función de un portador existente; la
-- existencia de cada capacidad cuenta como un bien (PUENTE axiológico NUESTRO: "tener
-- una capacidad es un bien"); además puede haber bienes extra no funcionales.
-- Un mundo = lista de capacidades (true = cumplida, false = frustrada) + e bienes extra.
def FeasFun (g s : Nat) : Prop := ∃ (l : List Bool) (e : Nat), g = l.length + e ∧ s = l.count false

-- La teoría funcional IMPLICA AsymDep (sin elección).
theorem functional_value_gives_asymdep : AsymDep FeasFun :=
  ⟨fun g s ⟨l, e, hg, hs⟩ => by
      have := @List.count_le_length Bool _ false l
      omega,
   fun g => ⟨[], g, by simp, rfl⟩⟩

-- PRECIO de ¬AsymDep: algún nivel factible NO es representable por la teoría funcional
-- (un MAL PRIMARIO, sin capacidad frustrada que lo porte) o algún bien no es factible
-- sin mal (clásico, vía asym_price).
theorem asymdep_denial_needs_primary_evil (Feas : Nat → Nat → Prop) (h : ¬ AsymDep Feas) :
    (∃ g s, Feas g s ∧ ¬ FeasFun g s) ∨ ∃ g, ¬ Feas g 0 :=
  match asym_price Feas h with
  | Or.inl ⟨g, s, hF, hlt⟩ => Or.inl ⟨g, s, hF, fun hf =>
      Nat.lt_irrefl g (Nat.lt_of_lt_of_le hlt (functional_value_gives_asymdep.1 g s hf))⟩
  | Or.inr hg => Or.inr hg

-- Mutante (muere por la teoría funcional): Feas ≡ True (mal primario) niega AsymDep y
-- contiene un nivel no funcional.
theorem asym_functional_mutant :
    ¬ AsymDep (fun _ _ => True) ∧ ¬ FeasFun 0 1 :=
  ⟨law_mut_no_asym.1, fun ⟨l, e, hg, hs⟩ => by
    have := @List.count_le_length Bool _ false l
    omega⟩

-- ============================================================
-- 154. OPPY COMPLETO (corrige (c)) y DASGUPTA DEFINICIONAL (declara (b))
-- ============================================================
-- (c) Oppy no usa la etiqueta: rechaza Profile314 por la agencia. Su opción NECESARIA
-- (estado inicial necesario físico) cae en ¬STPrem (§121) y el estado inicial no cumple
-- NINGÚN criterio físico (Hempel, §128). Si además la inducción es fiable bajo una
-- medida objetiva (§150), esa medida prefiere el orden o es arbitraria (0/clásico).
theorem oppy_full_price (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hN : OppyNecInitial M w0 ST) (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) (hk : k + 2 ≤ n)
    (hR : InductiveReliability p dec n k) :
    ¬ STPrem M w0 ST st ∧ (∃ o, ST w0 o ∧ M.NecEx w0 o ∧ ∀ Struct, ¬ PhysCrit M w0 Struct o) ∧
    ¬ InvPerm p (2 ^ n) ∧
    ((InvL p (LawSet dec k) (2 ^ n) ∧ ∃ i j, i < 2 ^ n ∧ j < 2 ^ n ∧ LawSet dec k i = true ∧
        LawSet dec k j = false ∧ p j < p i) ∨ ¬ InvL p (LawSet dec k) (2 ^ n)) :=
  ⟨oppy_necessary_option_exit M w0 ST st hN,
   match hN with | ⟨o, hNo, hSo⟩ => ⟨o, hSo, hNo, oppy_physical_vacuous M w0 o hNo⟩,
   (induction_selection_trichotomy p dec n k hk hR).1, (induction_selection_trichotomy p dec n k hk hR).2⟩

-- (b) DECLARACIÓN: `DasguptaRationalism` (§144) es A2 restringido a ContPlural:
-- `dasgupta_concedes_ground` es DEFINICIONAL (0 ax.). Lo prueba esta equivalencia.
theorem dasgupta_is_A2 (M : Model) (w0 : M.W) : DasguptaRationalism M w0 ↔ M.AxA2 w0 :=
  ⟨fun hR Y hne hall => hR Y ⟨hne, hall⟩, fun h2 Y hY => h2 Y hY.1 hY.2⟩

-- (a) DECLARACIÓN: el V de `blind_propensity_trilemma` es un umbral de p (tautología).
theorem functional_selection_threshold :
    SelectsByValue pBias (fun x => pBias 1 < pBias x) 2 := fun i j _ _ hi hj => by
  cases i with
  | zero =>
    cases j with
    | zero => exact absurd hi hj
    | succ m => exact Nat.lt_succ_self 1
  | succ m => exact absurd hi (Nat.lt_irrefl 1)

-- ============================================================
-- 155. REGRESO + INDUCCIÓN; RIGIDEZ (declaración)
-- ============================================================
-- Con el corpus de Hume y A3, NADA funda la totalidad contingente: todo miembro de un
-- fundamento existe y por "whatever is may not be" sería contingente (0 ax.).
theorem hume_no_total_bearer (M : Model) (w0 : M.W) (H : HumeCorpus M w0) (h3 : M.AxA3) :
    ¬ ∃ X, M.G w0 X (M.Cont w0) := fun ⟨X, hG⟩ =>
  have hA := h3 w0 X (M.Cont w0) hG
  match hA.1 with
  | ⟨x, hx⟩ => hA.2.2.2 x hx ⟨hA.2.1 x hx, H.mayNotBe x (hA.2.1 x hx)⟩

-- Regreso sin donante + inducción fiable ⇒ selector que prefiere el orden o arbitrario,
-- y SIN PORTADOR (clásico). HONESTIDAD: Hume mismo toma el cuerno escéptico
-- (Enquiry §4–5: la inferencia inductiva descansa en la costumbre, no en razón): para
-- él ese cuerno NO es vergonzoso, es su tesis.
theorem regress_induction_price (M : Model) (w0 : M.W) (H : HumeCorpus M w0) (h3 : M.AxA3)
    (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) (hk : k + 2 ≤ n)
    (hR : InductiveReliability p dec n k) :
    ¬ InvPerm p (2 ^ n) ∧
    ((InvL p (LawSet dec k) (2 ^ n) ∧ ∃ i j, i < 2 ^ n ∧ j < 2 ^ n ∧ LawSet dec k i = true ∧
        LawSet dec k j = false ∧ p j < p i) ∨ ¬ InvL p (LawSet dec k) (2 ^ n)) ∧
    ¬ ∃ X, M.G w0 X (M.Cont w0) :=
  ⟨(induction_selection_trichotomy p dec n k hk hR).1, (induction_selection_trichotomy p dec n k hk hR).2,
   hume_no_total_bearer M w0 H h3⟩

-- RIGIDEZ: la meta "los modelos rígidos son de medida cero" NO se logra. Es más, en el
-- análogo de grafos finitos el resultado conocido va en CONTRA: casi todo grafo finito
-- grande es asimétrico (Erdős & Rényi, "Asymmetric graphs", Acta Math. Acad. Sci.
-- Hungar. 14 (1963) 295–315, doi:10.1007/bf01895716). La rigidez es genérica, no rara.
-- El refugio rígido sigue BARATO sin el puente de partículas idénticas.
theorem rigid_refuge_declared : ∀ P : Bool → Prop, InvD MRig () P := rigid_all_invariant

-- ============================================================
-- 156. PUNTO FIJO (estilo Pearl): existencia como solución de un sistema de donantes
-- ============================================================
-- `don y v`: y es donante de v. Ecuación: si v tiene donantes, v existe ⇔ existen todos
-- sus donantes. `Nec v`: v está FORZADO a existir (□). Sin Nec, una raíz queda libre.
def FixSys {D : Type} (don : D → D → Prop) (Nec : D → Prop) (e : D → Prop) : Prop :=
  (∀ v, Nec v → e v) ∧ ∀ v, (∃ y, don y v) → (e v ↔ ∀ y, don y v → e y)

-- Indeterminación del todo: dos soluciones que difieren en algún v.
def Indet {D : Type} (don : D → D → Prop) (Nec : D → Prop) : Prop :=
  ∃ e1 e2 : D → Prop, FixSys don Nec e1 ∧ FixSys don Nec e2 ∧ ∃ v, e1 v ∧ ¬ e2 v

theorem fix_top {D : Type} (don : D → D → Prop) (Nec : D → Prop) : FixSys don Nec (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩

theorem fix_bot {D : Type} (don : D → D → Prop) : FixSys don (fun _ => False) (fun _ => False) :=
  ⟨fun _ h => h, fun _ ⟨y, hy⟩ => ⟨fun h => h.elim, fun h => h y hy⟩⟩

-- (i) CICLO cerrado A ↔ B sin ancla (D = Bool, cada uno donante del otro): ⊤ y ⊥.
def donCycle : Bool → Bool → Prop := fun y v => y ≠ v
theorem cycle_indet : Indet donCycle (fun _ => False) :=
  ⟨fun _ => True, fun _ => False, fix_top _ _,
   fix_bot _, true, trivial, id⟩

-- (ii) REGRESO infinito sin fuente (D = Nat, n+1 dona a n): todo-lleno y todo-vacío.
def donRegress : Nat → Nat → Prop := fun y v => y = v + 1
theorem regress_indet : Indet donRegress (fun _ => False) :=
  ⟨fun _ => True, fun _ => False, fix_top _ _,
   fix_bot _, (0 : Nat), trivial, id⟩

-- (iii) Sistema WF con raíz CONTINGENTE (true dona a false; nada forzado): 2 soluciones.
def donRoot : Bool → Bool → Prop := fun y v => y = true ∧ v = false
theorem contingent_root_indet : Indet donRoot (fun _ => False) :=
  ⟨fun _ => True, fun _ => False, fix_top _ _,
   fix_bot _, true, trivial, id⟩

-- (iii') ¬AsymDep como MAL PRIMARIO: el mal (false) sin donante y no forzado, el bien
-- (true) forzado: el mal queda libre (2 soluciones).
theorem primary_evil_indet : Indet (fun _ _ : Bool => False) (fun v => v = true) :=
  ⟨fun _ => True, fun v => v = true, fix_top _ _,
   ⟨fun _ h => h, fun _ ⟨_, f⟩ => f.elim⟩, false, trivial, fun h => Bool.noConfusion h⟩

-- (iv) Sólo con WF y TODA raíz NECESARIA (□) la solución es única: todo existe (clásico).
theorem fix_unique {D : Type} (don : D → D → Prop) (Nec : D → Prop) (hWF : WellFounded don)
    (hRoot : ∀ v, (¬ ∃ y, don y v) → Nec v) (e : D → Prop) (h : FixSys don Nec e) : ∀ v, e v :=
  fun v => hWF.induction (C := fun v => e v) v fun v ih =>
    match Classical.em (∃ y, don y v) with
    | Or.inl hd => (h.2 v hd).mpr ih
    | Or.inr hn => h.1 v (hRoot v hn)

theorem donRoot_wf : WellFounded donRoot :=
  ⟨fun v => by
    have hT : Acc donRoot true := Acc.intro true fun y hy => Bool.noConfusion hy.2
    cases v with
    | true => exact hT
    | false => exact Acc.intro false fun y hy => by rw [hy.1]; exact hT⟩

theorem necessary_root_unique : ∀ e, FixSys donRoot (fun v => v = true) e → ∀ v, e v :=
  fun e h => fix_unique donRoot _ donRoot_wf (fun v hv => by
    cases v with
    | true => rfl
    | false => exact (hv ⟨true, rfl, rfl⟩).elim) e h

-- TEOREMA UNIFICADO: ¬AsymDep (mal primario), ¬WF (ciclo / regreso) y raíz contingente
-- tienen el MISMO precio formal: la existencia del todo queda INDETERMINADA por el
-- sistema; sólo WF + raíz NECESARIA la determina. HONESTIDAD: la unicidad la da NUESTRA
-- premisa de necesidad de la raíz (Nec), no sale gratis; y la indeterminación no es
-- contradicción (cada sistema es consistente).
theorem pearl_unified :
    Indet donCycle (fun _ => False) ∧ Indet donRegress (fun _ => False) ∧
    Indet donRoot (fun _ => False) ∧ Indet (fun _ _ : Bool => False) (fun v => v = true) ∧
    (∀ e, FixSys donRoot (fun v => v = true) e → ∀ v, e v) :=
  ⟨cycle_indet, regress_indet, contingent_root_indet, primary_evil_indet, necessary_root_unique⟩

-- ============================================================
-- 157. SOLOMONOFF / MDL: tabla ad hoc vs ley, en el MISMO empate
-- ============================================================
-- Lenguaje FIJO de descripciones `dec` (cadenas < k+1 bits). Palomar (Kolmogorov, §90):
-- con k+1 ≤ n, menos de 2^(k+1) de las 2^n historias tienen descripción corta; casi
-- toda historia w0 sólo se SEÑALA con una tabla de ≈ n bits (sin elección).
theorem pointing_cost (dec : Nat → Nat) (n k : Nat) (hk : k + 1 ≤ n) :
    cntB (2 ^ n) (LawSet dec k) * 2 ^ (n - (k + 1)) < 2 ^ n ∧
    ∃ w, w < 2 ^ n ∧ LawSet dec k w = false :=
  ⟨lawlike_fraction dec n k hk, cnt_lt_exists _ _ (by
    have h1 := lawlike_count dec n k
    have h2 : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
    exact Nat.lt_of_lt_of_le h1 h2)⟩

-- ISOMORFISMO EPISTÉMICO: "tabla que señala w0" y "ley" predicen w0 con la MISMA
-- verosimilitud; su orden posterior es su orden PREVIO: es el mismo empate que
-- tie_irreducible (0 ax.).
theorem table_law_same_tie (pT qT pL qL c N : Nat) (hc : 0 < c) (hN : 0 < N) :
    FracLe (PostOdds pT qT c N) (PostOdds pL qL c N) ↔ FracLe (pT, qT) (pL, qL) :=
  equal_footing pT qT pL qL c N hc hN

-- Con prior de COMPRESIÓN 2^(−longitud), la ley corta (b bits) gana a la tabla (a bits).
theorem mdl_prefers_law (a b c N : Nat) (hab : b < a) (hc : 0 < c) (hN : 0 < N) :
    FracLt (PostOdds 1 (2 ^ a) c N) (PostOdds 1 (2 ^ b) c N) := by
  show 1 * c * (2 ^ b * N) < 1 * c * (2 ^ a * N)
  have h2 : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide) hab
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h2 hN) (by omega)

-- PINZA MDL (fusionada con §150): (a) sin prior de compresión (priors iguales) NO se
-- puede preferir la ley a la tabla: contra la inducción científica; (b) con prior de
-- compresión la ley gana, y el hecho bruto "w0 sin selector" cuesta una tabla de casi n
-- bits para casi toda w0 (penalizado). HONESTIDAD: todo es relativo a `dec` (hasta una
-- constante, invariancia de Kolmogorov, no formalizada aquí). La complejidad del
-- fundamento agencial (objeción de Dawkins) NO se prueba baja: queda como PREMISA
-- EXPLÍCITA (b < a para la hipótesis teísta), sin la cual la pinza no favorece al teísmo.
theorem mdl_pincer (dec : Nat → Nat) (n k p q a b c N : Nat) (hk : k + 1 ≤ n) (hab : b < a)
    (hc : 0 < c) (hN : 0 < N) :
    ¬ FracLt (PostOdds p q c N) (PostOdds p q c N) ∧
    FracLt (PostOdds 1 (2 ^ a) c N) (PostOdds 1 (2 ^ b) c N) ∧
    ∃ w, w < 2 ^ n ∧ LawSet dec k w = false :=
  ⟨fun h => Nat.lt_irrefl _ h, mdl_prefers_law a b c N hab hc hN, (pointing_cost dec n k hk).2⟩

-- ============================================================
-- 158. PINZA DE SPINOZA y ESPEJO DE ROWE
-- ============================================================
-- □G ∧ □(G → w0) ⊢ □w0: un fundamento necesario y NECESITANTE vuelve necesario lo
-- fundado. Con un contingente (A1) eso es ⊥ (0 ax.). Vale para el fundamento
-- impersonal determinista (Spinoza) Y para el agente cuya elección está determinada
-- por la bondad (Rowe): el precio es SIMÉTRICO.
theorem spinoza_rowe_collapse (M : Model) (w0 : M.W) (h1 : M.AxA1 w0) (X : M.D → Prop)
    (hNecX : ∀ v, M.R w0 v → M.JointEx v X)
    (hDet : ∀ v, M.R w0 v → M.JointEx v X → M.JointEx v (M.Cont w0)) : False :=
  match h1 with
  | ⟨c, hE, v, hv, hn⟩ => hn (hDet v hv (hNecX v hv) c ⟨hE, v, hv, hn⟩)

-- No determinista ⇒ poder indeterminista (theorem2c), que con STPrem + nChance NO es
-- azar (§139) y, para el naturalista de Oppy, no tiene portador (clásico).
theorem spinoza_pincer (M : Model) (w0 : M.W) (ax : M.CoreAxioms w0) :
    ¬ M.NecessitatingGrounding w0 ∧
    ∃ X, M.IndeterministicPower w0 X (M.Cont w0) ∧ ∀ u, X u → M.NecEx w0 u :=
  ⟨Model.theorem2a_no_necessitating_grounding M w0 ax, Model.theorem2c_indeterministic_power M w0 ax⟩

-- RAZÓN NO NECESITANTE: sólo se prueba su CONSISTENCIA (M3: poder indeterminista de
-- un fundamento necesario junto a cualquier ordenación de valor). NO se formaliza que
-- explique CONTRASTIVAMENTE; el precio queda SIMÉTRICO: el teísta paga razones no
-- necesitantes, el naturalista azar sin portador o hecho bruto.
theorem nonnecessitating_reason_consistent :
    ∃ X, M3.IndeterministicPower .w0 X (M3.Cont .w0) ∧ (∀ z, X z → M3.NecEx .w0 z) :=
  Model.theorem2c_indeterministic_power M3 .w0 m3_core

-- ============================================================
-- 159. SWAP DE INDISCERNIBLES: la rigidez exige hecceidades
-- ============================================================
def swapD {D : Type} [DecidableEq D] (a b : D) (x : D) : D :=
  if x = a then b else if x = b then a else x

theorem swapD_inv {D : Type} [DecidableEq D] (a b x : D) : swapD a b (swapD a b x) = x := by
  unfold swapD
  by_cases h1 : x = a
  · subst h1; by_cases h2 : b = x <;> simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

-- Dos individuos con el MISMO perfil modal y leyes CUALITATIVAS (G invariante bajo su
-- intercambio) ⇒ involución no trivial que fija w0 ⇒ el modelo NO es rígido (sin elección;
-- usa propext vía simp en swapD_inv).
def twinAut (M : Model) [DecidableEq M.D] (a b : M.D) (hE : ∀ w, M.E w a ↔ M.E w b)
    (hG : ∀ w X Y, M.G w X Y ↔ M.G w (fun z => X (swapD a b z)) (fun z => Y (swapD a b z))) :
    Aut M where
  fW := id
  gW := id
  fD := swapD a b
  gD := swapD a b
  lW := fun _ => rfl
  rW := fun _ => rfl
  lD := swapD_inv a b
  rD := swapD_inv a b
  pR := fun _ _ => Iff.rfl
  pE := fun w x => by
    show M.E w x ↔ M.E w (swapD a b x)
    unfold swapD
    by_cases h1 : x = a
    · subst h1; simp; exact hE w
    · by_cases h2 : x = b
      · subst h2; simp [h1]; exact (hE w).symm
      · simp [h1, h2]
  pG := hG

theorem qualitative_twins_not_rigid (M : Model) (w0 : M.W) [DecidableEq M.D] (a b : M.D)
    (hab : a ≠ b) (hE : ∀ w, M.E w a ↔ M.E w b)
    (hG : ∀ w X Y, M.G w X Y ↔ M.G w (fun z => X (swapD a b z)) (fun z => Y (swapD a b z))) :
    ¬ ∀ P : M.D → Prop, InvD M w0 P := fun h => by
  have e := (inv_all_iff_rigid M w0).mp h (twinAut M a b hE hG) rfl a
  have : swapD a b a = b := by unfold swapD; simp
  exact hab (this.symm.trans e).symm

-- Contrapositivo: en un modelo RÍGIDO, dos individuos distintos difieren en perfil
-- modal o las leyes NO son cualitativas (distinguen por identidad: HECCEIDAD) (clásico).
theorem rigid_requires_haecceity (M : Model) (w0 : M.W) [DecidableEq M.D]
    (hR : ∀ P : M.D → Prop, InvD M w0 P) (a b : M.D) (hab : a ≠ b) :
    (¬ ∀ w, M.E w a ↔ M.E w b) ∨
    ¬ ∀ w X Y, M.G w X Y ↔ M.G w (fun z => X (swapD a b z)) (fun z => Y (swapD a b z)) :=
  Classical.byContradiction fun hn =>
    qualitative_twins_not_rigid M w0 a b hab
      (Classical.byContradiction fun h => hn (Or.inl h))
      (Classical.byContradiction fun h => hn (Or.inr h)) hR

-- Mutante: dos gemelos cualitativos (MTwin: ambos existen siempre, sin fundamentos) ⇒
-- no rígido. Sobreviviente: MRig es rígido SIN hecceidad porque sus individuos difieren
-- en perfil modal (uno existe, el otro no). HONESTIDAD: el precio sólo muerde si hay
-- gemelos cualitativos (PUENTE: partículas idénticas).
def MTwin : Model where
  W := Unit
  R := fun _ _ => True
  D := Bool
  E := fun _ _ => True
  G := fun _ _ _ => False

theorem twin_mutant : ¬ ∀ P : Bool → Prop, InvD MTwin () P :=
  @qualitative_twins_not_rigid MTwin () (inferInstanceAs (DecidableEq Bool)) true false (fun h => Bool.noConfusion h)
    (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl)

theorem rigid_survivor_profiles : (∀ P : Bool → Prop, InvD MRig () P) ∧ ¬ (MRig.E () true ↔ MRig.E () false) :=
  ⟨rigid_all_invariant, fun h => Bool.noConfusion (h.mp rfl)⟩

-- ============================================================
-- 160. ANTI-DAWKINS: qué cuesta describir en un lenguaje FIJO
-- ============================================================
-- Lenguaje fijo: `dec` asigna a cada código c un umbral/mundo dec c. Nombrar TODOS los
-- N umbrales posibles (fronteras x < t, t < N) con códigos < D exige D ≥ N (palomar,
-- `kolmogorov_counting`): una frontera arbitraria cuesta ≈ log N bits (sin elección).
theorem cnt_all_true (P : Nat → Bool) (N : Nat) (h : ∀ t, t < N → P t = true) : cntB N P = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show cntB N P + (if P N then 1 else 0) = N + 1
    rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h N (Nat.lt_succ_self N)]; rfl

theorem threshold_naming_cost (dec : Nat → Nat) (N D : Nat)
    (h : ∀ t, t < N → img dec D t = true) : N ≤ D := by
  have := kolmogorov_counting dec N D
  rw [cnt_all_true _ N h] at this; exact this

-- El predicado ZAB ("sin frontera", constante) tiene UN código para todo N; pero NO
-- señala w0: no distingue ningún par de mundos (0 ax.).
theorem zab_constant_no_pointing (interp : Nat → Nat → Bool) (c0 : Nat)
    (h : ∀ x, interp c0 x = true) : ∀ w w', interp c0 w = interp c0 w' :=
  fun w w' => (h w).trans (h w').symm

-- DECLARACIÓN (Dawkins): que el fundamento agencial tenga complejidad CONSTANTE c_ag es
-- PREMISA (agencia primitiva), NO teorema. Y ZAB sola no señala w0: señalar w0 sigue
-- costando ≈ log N salvo un principio que lo determine (`pointing_cost`, §157).
theorem dawkins_ledger :
    type_of% threshold_naming_cost ∧ type_of% zab_constant_no_pointing ∧ type_of% pointing_cost :=
  ⟨threshold_naming_cost, zab_constant_no_pointing, pointing_cost⟩

-- ============================================================
-- 161. ANTI-ROWE y SIMETRÍA RESIDUAL; FACTURA COMPARADA
-- ============================================================
def BestW (val : Nat → Nat) (w : Nat) : Prop := ∀ w', val w' ≤ val w
def DeterminedBy (val : Nat → Nat) (w0 : Nat) : Prop := (∃ w, BestW val w) ∧ ∀ w, BestW val w → w = w0

-- (i) Cadena abierta (sin máximo): la bondad no elige ningún mundo (0 ax.).
theorem open_chain_no_best (val : Nat → Nat) (h : ∀ w, ∃ w', val w < val w') :
    ∀ w0, ¬ DeterminedBy val w0 := fun _ ⟨⟨w, hw⟩, _⟩ =>
  match h w with | ⟨w', hlt⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (hw w'))

-- (ii) Empate de óptimos (w1 ≠ w2 igualmente buenos y máximos): la bondad NO determina
-- w0: el espejo de Rowe (`spinoza_rowe_collapse`) pierde su premisa hDet (0 ax.).
theorem tie_no_determination (val : Nat → Nat) (w1 w2 : Nat) (hne : w1 ≠ w2)
    (h1 : BestW val w1) (h2 : BestW val w2) : ∀ w0, ¬ DeterminedBy val w0 :=
  fun _ ⟨_, hU⟩ => hne ((hU w1 h1).trans (hU w2 h2).symm)

-- (iii) SIMETRÍA RESIDUAL: ninguna regla determinista EQUIVARIANTE (que respete el
-- intercambio de las dos opciones) elige ante un empate (sin elección). Vale para una ley
-- impersonal Y para la elección del agente: elegir es romper la simetría.
theorem tie_breaks_equivariance (r : (Bool → Nat) → Bool)
    (hEq : ∀ v, r (fun b => v (!b)) = !(r v)) (v : Bool → Nat) (hv : v true = v false) : False := by
  have e : (fun b => v (!b)) = v := funext fun b => by cases b <;> simp [hv]
  have h := hEq v
  rw [e] at h
  cases hr : r v <;> rw [hr] at h <;> exact Bool.noConfusion h

-- Ni siquiera hay explicación CONTRASTIVA por valor entre óptimos empatados (0 ax.).
theorem tie_no_contrastive (val : Nat → Nat) (w1 w2 : Nat) (h : val w1 = val w2) :
    ¬ val w2 < val w1 ∧ ¬ val w1 < val w2 :=
  ⟨fun hl => Nat.lt_irrefl _ (h ▸ hl), fun hl => Nat.lt_irrefl _ (h ▸ hl)⟩

-- Mutante: una regla NO equivariante (siempre `true`) sí elige: parámetro arbitrario.
theorem arbitrary_rule_mutant : ¬ ∀ v : Bool → Nat, (fun _ : Bool → Nat => true) (fun b => v (!b)) =
    !((fun _ : Bool → Nat => true) v) := fun h => Bool.noConfusion (h (fun _ => 0))

-- FACTURA COMPARADA (conjunción de enunciados probados):
--  ATEO: umbral/frontera arbitrario (≈ log N bits, `threshold_naming_cost`) + selección
--        bruta de w0 (`pointing_cost`), y ante un empate una ley determinista o rompe la
--        equivariancia (parámetro arbitrario) o colapsa (Spinoza, `spinoza_rowe_collapse`).
--  TEÍSTA: la elección ante el empate rompe IGUAL la simetría (`tie_breaks_equivariance`)
--        y no tiene explicación contrastiva por valor (`tie_no_contrastive`); sólo la
--        premisa "la elección libre cuenta como explicación" (agencia libre PRIMITIVA)
--        la cubre. Si la bondad determinara la elección, colapsaría también (Rowe).
--  HONESTIDAD: el residuo es SIMÉTRICO en forma; la diferencia está en si se acepta la
--  agencia libre como explicación (premisa teísta) frente a selección bruta.
theorem comparative_bill :
    type_of% threshold_naming_cost ∧ type_of% pointing_cost ∧ type_of% spinoza_rowe_collapse ∧
    type_of% tie_breaks_equivariance ∧ type_of% tie_no_contrastive ∧
    type_of% open_chain_no_best ∧ type_of% tie_no_determination :=
  ⟨threshold_naming_cost, pointing_cost, spinoza_rowe_collapse, tie_breaks_equivariance,
   tie_no_contrastive, open_chain_no_best, tie_no_determination⟩

-- ============================================================
-- 162. HOJA "BELL" v3.18: columna CARTEL (qué tesis de su PROPIO campo retracta)
-- ============================================================
-- Refugio / salida        | Precio v3.17            | Precio v3.18 (teorema)                         | Vergüenza: tesis propia que retracta       | Estado
-- empate (tie_survivor)   | media                   | induction_trilemma / induction_needs_borne_    | (I) fiabilidad de la inducción científica   | SUBE a ALTA para el naturalista
--                         |                         | selector: uniforme ⇒ inducción falla; fiable ⇒  | (escepticismo); (II) nChance (Papineau):    | metafísico; consistente; el
--                         |                         | prefiere el orden o es arbitraria; sin portador | selección objetiva sin portador; (III)      | empate de VEROSIMILITUD sigue
--                         |                         |                                                | natExhausts (portador no físico)            | irreducible; PUENTE medida↔portador
-- tercer cuerno           | tautología (árbitro a)  | V = legaliformidad fijada antes de p:           | igual que la fila anterior                  | corrige (a); agencia INTENCIONAL
--                         |                         | reliable_prefers_order (sin elección)           |                                             | NO probada
-- ¬AsymDep                | barata                  | functional_value_gives_asymdep;                 | teleosemántica naturalista (Millikan):      | SUBE a media (PUENTE axiológico:
--                         |                         | asymdep_denial_needs_primary_evil               | exige mal primario sin función frustrada    | "tener capacidad es un bien")
-- regreso (Bliss/Hume)    | media                   | hume_no_total_bearer, regress_induction_price   | inducción fiable sin portador; Hume acepta  | SUBE para el no-humeano; para
--                         |                         |                                                | el escepticismo (NO le avergüenza)          | Hume sigue consistente y suyo
-- ramificado (Schmid–M.)  | media                   | branching_alone_insufficient, branching_price  | ¬WF + ¬recombinación causal                 | media (sin cambio)
-- rigidez (rigid_survivor)| media vía PUENTE        | NO logrado; Erdős–Rényi: la rigidez es genérica | ninguna sin el puente                       | SIGUE BARATA sin puente
-- "físico" etiqueta       | alta                    | sin cambio; Oppy COMPLETO: oppy_full_price      | Oppy: estado inicial necesario sin ningún   | etiqueta: alta; Oppy completo:
--                         |                         |                                                | criterio físico + medida que prefiere orden | media-alta, consistente
-- Dasgupta                | "concede"               | dasgupta_is_A2: DEFINICIONAL (árbitro b)        | ninguna: sube al piso 2                     | se declara definicional
-- ¬WF / raíz contingente  | (varios)                | pearl_unified: ciclo, regreso, raíz contingente | ninguna lógica: el todo queda INDETERMINADO | mismo precio formal; la unicidad
--   / ¬AsymDep (Pearl)    |                         | y mal primario ⇒ ≥2 puntos fijos                | (ni la física fija qué existe)              | la da NUESTRA premisa Nec
-- MDL / Solomonoff        | —                       | mdl_pincer, table_law_same_tie, pointing_cost   | sin prior de compresión: no puede preferir  | consistente; Dawkins: c_ag
--                         |                         |                                                | ley a tabla (contra inducción científica)   | constante es PREMISA
-- Spinoza / Rowe          | —                       | spinoza_rowe_collapse, spinoza_pincer          | ley impersonal determinista ⇒ ¬Cont w0      | SIMÉTRICO: también colapsa el
--                         |                         |                                                | (necesitarismo)                             | teísta si la bondad determina
-- empate de óptimos       | —                       | tie_breaks_equivariance, tie_no_contrastive,   | ateo: parámetro arbitrario + selección bruta| residuo SIMÉTRICO; el teísta
--                         |                         | open_chain_no_best, tie_no_determination       | teísta: agencia libre primitiva (premisa)   | paga una premisa explícita
-- rigidez (hecceidad)     | media vía PUENTE        | qualitative_twins_not_rigid,                   | gemelos cualitativos ⇒ no rígido: rígido    | SIGUE BARATA si no hay gemelos
--                         |                         | rigid_requires_haecceity                       | exige hecceidades primitivas                | cualitativos (MRig)
theorem bell_sheet_v318 :
    type_of% bell_sheet_v317 ∧ type_of% induction_trilemma ∧ type_of% induction_needs_borne_selector ∧
    type_of% induction_selection_trichotomy ∧ type_of% uniform_no_induction ∧
    type_of% functional_value_gives_asymdep ∧ type_of% asymdep_denial_needs_primary_evil ∧
    type_of% regress_induction_price ∧ type_of% oppy_full_price ∧ type_of% dasgupta_is_A2 ∧
    type_of% pearl_unified ∧ type_of% mdl_pincer ∧ type_of% spinoza_pincer ∧
    type_of% rigid_requires_haecceity ∧ type_of% comparative_bill ∧ type_of% dawkins_ledger :=
  ⟨bell_sheet_v317, induction_trilemma, induction_needs_borne_selector,
   induction_selection_trichotomy, uniform_no_induction, functional_value_gives_asymdep,
   asymdep_denial_needs_primary_evil, regress_induction_price, oppy_full_price, dasgupta_is_A2,
   pearl_unified, mdl_pincer, spinoza_pincer, rigid_requires_haecceity, comparative_bill,
   dawkins_ledger⟩

theorem abyss_theorem_v318 :
    type_of% abyss_theorem_v317 ∧ type_of% exits_finite_classification ∧
    type_of% each_exit_consistent ∧ type_of% bell_sheet_v318 :=
  ⟨abyss_theorem_v317, exits_finite_classification, each_exit_consistent, bell_sheet_v318⟩

-- ============================================================
-- 163. CONSISTENCIA y MUTANTES v3.18
-- ============================================================
theorem abyss_consistent_v318 :
    type_of% abyss_consistent_v317 ∧ type_of% induction_survivors ∧ type_of% rigid_refuge_declared ∧
    type_of% nonnecessitating_reason_consistent ∧ type_of% rigid_survivor_profiles ∧
    type_of% pearl_unified :=
  ⟨abyss_consistent_v317, induction_survivors, rigid_refuge_declared,
   nonnecessitating_reason_consistent, rigid_survivor_profiles, pearl_unified⟩

theorem abyss_mutants_v318 :
    type_of% induction_mutants ∧ type_of% asym_functional_mutant ∧ type_of% twin_mutant ∧
    type_of% arbitrary_rule_mutant ∧ type_of% necessary_root_unique ∧ type_of% abyss_mutants_v317 :=
  ⟨induction_mutants, asym_functional_mutant, twin_mutant, arbitrary_rule_mutant,
   necessary_root_unique, abyss_mutants_v317⟩

-- ============================================================
-- 164. TABLA `#print axioms` v3.18 (Lean 4.36.0, teoremas de §150–§163)
-- ============================================================
--   wmass_split                              SIN ELECCIÓN (propext, Quot.sound)
--   cnt_split                                SIN ELECCIÓN (propext, Quot.sound)
--   wmass_ite                                SIN ELECCIÓN (propext)
--   law_half                                 SIN ELECCIÓN (propext, Quot.sound)
--   uniform_no_induction                     SIN ELECCIÓN (propext, Quot.sound)
--   reliable_not_inv                         SIN ELECCIÓN (propext, Quot.sound)
--   invL_eq                                  SIN ELECCIÓN (propext)
--   wmass_pos                                SIN ELECCIÓN (propext)
--   cnt_lt_exists                            SIN ELECCIÓN (propext)
--   reliable_prefers_order                   SIN ELECCIÓN (propext, Quot.sound)
--   induction_selection_trichotomy           CLÁSICO (propext, Classical.choice, Quot.sound)
--   induction_trilemma                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   induction_needs_borne_selector           CLÁSICO (propext, Classical.choice, Quot.sound)
--   induction_mutants                        SIN ELECCIÓN (propext, Quot.sound)
--   induction_survivors                      SIN ELECCIÓN (propext, Quot.sound)
--   functional_value_gives_asymdep           SIN ELECCIÓN (propext, Quot.sound)
--   asymdep_denial_needs_primary_evil        CLÁSICO (propext, Classical.choice, Quot.sound)
--   asym_functional_mutant                   SIN ELECCIÓN (propext, Quot.sound)
--   oppy_full_price                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   dasgupta_is_A2                           CONSTRUCTIVO (0 axiomas)
--   functional_selection_threshold           CONSTRUCTIVO (0 axiomas)
--   hume_no_total_bearer                     CONSTRUCTIVO (0 axiomas)
--   regress_induction_price                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   rigid_refuge_declared                    CONSTRUCTIVO (0 axiomas)
--   fix_top                                  CONSTRUCTIVO (0 axiomas)
--   fix_bot                                  CONSTRUCTIVO (0 axiomas)
--   cycle_indet                              CONSTRUCTIVO (0 axiomas)
--   regress_indet                            CONSTRUCTIVO (0 axiomas)
--   contingent_root_indet                    CONSTRUCTIVO (0 axiomas)
--   primary_evil_indet                       CONSTRUCTIVO (0 axiomas)
--   fix_unique                               CLÁSICO (propext, Classical.choice, Quot.sound)
--   donRoot_wf                               CONSTRUCTIVO (0 axiomas)
--   necessary_root_unique                    CLÁSICO (propext, Classical.choice, Quot.sound)
--   pearl_unified                            CLÁSICO (propext, Classical.choice, Quot.sound)
--   pointing_cost                            SIN ELECCIÓN (propext, Quot.sound)
--   table_law_same_tie                       SIN ELECCIÓN (propext)
--   mdl_prefers_law                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   mdl_pincer                               CLÁSICO (propext, Classical.choice, Quot.sound)
--   spinoza_rowe_collapse                    CONSTRUCTIVO (0 axiomas)
--   spinoza_pincer                           CLÁSICO (propext, Classical.choice, Quot.sound)
--   nonnecessitating_reason_consistent       CLÁSICO (propext, Classical.choice, Quot.sound)
--   swapD_inv                                SIN ELECCIÓN (propext)
--   qualitative_twins_not_rigid              SIN ELECCIÓN (propext)
--   rigid_requires_haecceity                 CLÁSICO (propext, Classical.choice, Quot.sound)
--   twin_mutant                              SIN ELECCIÓN (propext)
--   rigid_survivor_profiles                  CONSTRUCTIVO (0 axiomas)
--   cnt_all_true                             CONSTRUCTIVO (0 axiomas)
--   threshold_naming_cost                    SIN ELECCIÓN (propext, Quot.sound)
--   zab_constant_no_pointing                 CONSTRUCTIVO (0 axiomas)
--   dawkins_ledger                           SIN ELECCIÓN (propext, Quot.sound)
--   open_chain_no_best                       CONSTRUCTIVO (0 axiomas)
--   tie_no_determination                     CONSTRUCTIVO (0 axiomas)
--   tie_breaks_equivariance                  SIN ELECCIÓN (propext, Quot.sound)
--   tie_no_contrastive                       CONSTRUCTIVO (0 axiomas)
--   arbitrary_rule_mutant                    CONSTRUCTIVO (0 axiomas)
--   comparative_bill                         SIN ELECCIÓN (propext, Quot.sound)
--   bell_sheet_v318                          CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_theorem_v318                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_consistent_v318                    CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_mutants_v318                       CLÁSICO (propext, Classical.choice, Quot.sound)
-- Ningún axioma propio; ningún sorry.

-- ============================================================
-- 165. PUENTES ANCLADOS EN EL CORPUS DEL RIVAL (Ivan t3435u)
-- ============================================================
-- Convención (como §118): cada campo lleva su cita VERIFICADA el 2026-11-25 en la
-- fuente indicada; "PUENTE" marca la traducción formal, que es NUESTRA.
--
-- (1) CARROLL, S. M. (2018), arXiv:1802.02231v2 (paginación del PDF de arXiv), p. 14:
-- "it is sometimes suggested that the regularities we label 'laws of nature' are
-- inexplicable in the absence of some entity that ensures those laws are obeyed, as if
-- the reliability of such laws implies the existence of a legislative body or a
-- law-enforcement agency. It is precisely this kind of intuitive and metaphorical
-- reasoning that we should be suspicious of in this context."
-- Carroll PRESUPONE la fiabilidad de las leyes y rechaza el legislador. PUENTE:
-- "reliability of such laws" ↦ `InductiveReliability` bajo la medida objetiva (§150).
structure CarrollReliabilityCorpus (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) : Prop where
  base : CarrollCorpus M w0 ST
  lawsReliable : InductiveReliability p dec n k

-- Con su `noNecessary` (pp. 14, 16) y A3, NADA funda la totalidad contingente (clásico).
theorem carroll_no_total_bearer (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (C : CarrollCorpus M w0 ST) (h3 : M.AxA3) : ¬ ∃ X, M.G w0 X (M.Cont w0) := fun ⟨X, hG⟩ =>
  have hA := h3 w0 X (M.Cont w0) hG
  match hA.1 with
  | ⟨x, hx⟩ => C.noNecessary ⟨x, hA.2.1 x hx, fun v hv => Classical.byContradiction fun hn =>
      hA.2.2.2 x hx ⟨hA.2.1 x hx, v, hv, hn⟩⟩

-- PRECIO (clásico): el corpus de Carroll se compromete a una medida fiable NO invariante,
-- que prefiere el orden o es arbitraria, y SIN PORTADOR. No retracta nada: es lo que él
-- afirma ("regularidades fiables sin legislador"); el cartel es el cuerno (II) dicho
-- con sus palabras.
theorem carroll_reliability_price (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) (hk : k + 2 ≤ n)
    (C : CarrollReliabilityCorpus M w0 ST p dec n k) (h3 : M.AxA3) :
    ¬ InvPerm p (2 ^ n) ∧
    ((InvL p (LawSet dec k) (2 ^ n) ∧ ∃ i j, i < 2 ^ n ∧ j < 2 ^ n ∧ LawSet dec k i = true ∧
        LawSet dec k j = false ∧ p j < p i) ∨ ¬ InvL p (LawSet dec k) (2 ^ n)) ∧
    ¬ ∃ X, M.G w0 X (M.Cont w0) :=
  ⟨(induction_selection_trichotomy p dec n k hk C.lawsReliable).1,
   (induction_selection_trichotomy p dec n k hk C.lawsReliable).2,
   carroll_no_total_bearer M w0 ST C.base h3⟩

-- CONSISTENTE: M_Carroll_Local + medida sesgada al orden (n = 2, k = 0).
theorem carroll_reliability_consistent :
    CarrollReliabilityCorpus M_Carroll_Local .w0 ST_all pOrder (fun _ => 0) 2 0 ∧
    ¬ ∃ X, M_Carroll_Local.G .w0 X (M_Carroll_Local.Cont .w0) :=
  ⟨⟨carroll_corpus_consistent.1, induction_mutants.1⟩, naturalist_selector_bearerless⟩

-- (2) PAPINEAU, D. "Naturalism", Stanford Encyclopedia of Philosophy (1.ª ed. 22-02-2007;
-- revisión sustantiva 31-03-2020), plato.stanford.edu/entries/naturalism/:
--  · introducción: "the methodological component ... claims some kind of general
--    authority for the scientific method."  PUENTE: autoridad del método científico ↦
--    fiabilidad inductiva bajo la medida objetiva.
--  · §1.3: "the chances of those effects are fully fixed by prior physical circumstances"
--    (= nChance, ya en §NaturalistCommitments).
--  · §1.3: "Once more, it seems that anything that makes a difference to the physical
--    realm must itself be physical."  PUENTE: hacer diferencia = ser miembro de un
--    fundamento de algo (G).
structure PapineauCorpus (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop)
    (Chancy : (M.D → Prop) → Prop) (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) : Prop where
  sciAuthority : InductiveReliability p dec n k
  chanceFixed : ChanceNeedsST M w0 ST Chancy
  physicalDifference : ∀ X Y, M.G w0 X Y → ∀ x, X x → ST w0 x

-- PUENTE restante, como PREMISA EXPLÍCITA: una medida objetiva NO invariante sobre las
-- historias totales hace diferencia a lo físico y por tanto tiene portador que funda Cont.
def MeasureBorne (M : Model) (w0 : M.W) (p : Nat → Nat) (N : Nat) : Prop :=
  ¬ InvPerm p N → ∃ X, M.G w0 X (M.Cont w0)

-- RETRACTACIÓN CONDICIONAL (sin elección): corpus de Papineau + A3 + STPrem + el PUENTE ⊢ ⊥.
-- Papineau debe soltar UNA: la autoridad del método científico (inducción), la
-- fisicalidad de lo que hace diferencia, STPrem (contingencia de lo físico), o el puente.
theorem papineau_retracts (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) (hk : k + 2 ≤ n)
    (P : PapineauCorpus M w0 ST Chancy p dec n k) (h3 : M.AxA3) (hST : STPrem M w0 ST st)
    (hB : MeasureBorne M w0 p (2 ^ n)) : False :=
  naturalist_selector_no_bearer M w0 ST st ⟨P.physicalDifference⟩ h3 hST
    (hB (reliable_not_inv p dec n k hk P.sciAuthority))

-- SOBREVIVIENTE CONSISTENTE: el corpus de Papineau vale en M_Carroll_Local con una
-- medida fiable; lo que FALLA allí es el PUENTE (la medida no tiene portador).
theorem papineau_survivor :
    PapineauCorpus M_Carroll_Local .w0 ST_all ChAll pOrder (fun _ => 0) 2 0 ∧
    ¬ MeasureBorne M_Carroll_Local .w0 pOrder (2 ^ 2) :=
  ⟨⟨induction_mutants.1, fun _ h => h, fun _ _ _ _ _ => trivial⟩,
   fun hB => naturalist_selector_bearerless (hB (reliable_not_inv pOrder _ 2 0 (Nat.le_refl 2)
     induction_mutants.1))⟩

-- (3) FOOT, P. (2001) Natural Goodness, Oxford: Clarendon Press. Citas verificadas SÓLO
-- en fuentes SECUNDARIAS concordantes (no se tuvo acceso al texto primario):
--  p. 5: "I want to show moral evil as 'a kind of natural defect.'"; p. 27: "moral
--  defect is a form of natural defect"; p. 33: "The way an individual should be is
--  determined by what is needed for development, self-maintenance, and reproduction"
--  (A. Armstrong, "Reading Philippa Foot's Natural Goodness"; Maverick Philosopher,
--  2016-12-06; reseña de Sadler, Pacific University).
--  PUENTE: "defecto natural" ↦ capacidad frustrada de un portador existente, y la
--  existencia de cada capacidad cuenta como un bien (FeasFun, §153).
structure FootCorpus (Feas : Nat → Nat → Prop) : Prop where
  evilIsDefect : ∀ g s, Feas g s → FeasFun g s

-- Con Foot, la simetría de Law es FALSA (sin elección): ningún nivel factible tiene más
-- mal que bien.
theorem foot_law_incompatible (Feas : Nat → Nat → Prop) (F : FootCorpus Feas) :
    ¬ LawSymmetry Feas := fun hS =>
  match hS.2 1 with
  | ⟨g, s, hF, hle⟩ => Nat.not_succ_le_self g
      (Nat.le_trans hle (functional_value_gives_asymdep.1 g s (F.evilIsDefect g s hF)))

-- Con Foot, negar AsymDep sólo es posible si algún nivel de bien es INFACTIBLE sin mal
-- (clásico): el precio de ¬AsymDep para un naturalista ético de Foot.
theorem foot_asymdep_denial_price (Feas : Nat → Nat → Prop) (F : FootCorpus Feas)
    (h : ¬ AsymDep Feas) : ∃ g, ¬ Feas g 0 :=
  match asymdep_denial_needs_primary_evil Feas h with
  | Or.inl ⟨g, s, hF, hn⟩ => (hn (F.evilIsDefect g s hF)).elim
  | Or.inr hg => hg

-- Consistente y mutante: FeasFun cumple Foot y AsymDep; Feas ≡ True viola Foot.
theorem foot_consistent_mutant :
    FootCorpus FeasFun ∧ AsymDep FeasFun ∧ ¬ FootCorpus (fun _ _ => True) :=
  ⟨⟨fun _ _ h => h⟩, functional_value_gives_asymdep,
   fun F => asym_functional_mutant.2 (F.evilIsDefect 0 1 trivial)⟩

-- ============================================================
-- 166. HOJA DE RETRACTACIONES v3.19: columna "retracta: cita"
-- ============================================================
-- Autor (cita verificada)                    | Teorema                       | Retracta / precio
-- Carroll 2018 p. 14 ("reliability of such   | carroll_reliability_price     | nada: ASUME medida fiable no invariante
--   laws" sin "legislative body")            |                               | y SIN portador (cuerno II, con sus palabras)
-- Papineau SEP 2020 ("general authority for  | papineau_retracts             | UNA de: autoridad del método científico,
--   the scientific method"; "anything that   |                               | fisicalidad de lo que hace diferencia,
--   makes a difference to the physical realm |                               | STPrem, o el PUENTE MeasureBorne
--   must itself be physical")                | papineau_survivor             | consistente negando el PUENTE
-- Foot 2001 pp. 5, 27, 33 (fuentes           | foot_law_incompatible,        | la simetría de Law; ¬AsymDep exige bienes
--   secundarias)                             | foot_asymdep_denial_price     | infactibles sin mal
theorem retraction_sheet_v319 :
    type_of% carroll_reliability_price ∧ type_of% carroll_reliability_consistent ∧
    type_of% papineau_retracts ∧ type_of% papineau_survivor ∧
    type_of% foot_law_incompatible ∧ type_of% foot_asymdep_denial_price ∧
    type_of% foot_consistent_mutant ∧ type_of% bell_sheet_v318 :=
  ⟨carroll_reliability_price, carroll_reliability_consistent, papineau_retracts, papineau_survivor,
   foot_law_incompatible, foot_asymdep_denial_price, foot_consistent_mutant, bell_sheet_v318⟩

theorem abyss_theorem_v319 :
    type_of% abyss_theorem_v318 ∧ type_of% retraction_sheet_v319 ∧
    type_of% abyss_consistent_v318 ∧ type_of% abyss_mutants_v318 :=
  ⟨abyss_theorem_v318, retraction_sheet_v319, abyss_consistent_v318, abyss_mutants_v318⟩

-- ============================================================
-- 167. ASIMETRÍA ACOTADA: AsymDepBounded c (Ivan t3436u)
-- ============================================================
-- Generaliza AsymDep (§ que define `AsymDep`, c = 1): cada unidad de capacidad (bien)
-- puede soportar a lo sumo c unidades de mal, con c > 0 FINITO; y todo nivel de bien es
-- factible sin mal.
def AsymDepBounded (c : Nat) (Feas : Nat → Nat → Prop) : Prop :=
  (∀ g s, Feas g s → s ≤ c * g) ∧ ∀ g, Feas g 0

-- AsymDep es el caso c = 1 (sin elección).
theorem asymdep_is_bounded_one (Feas : Nat → Nat → Prop) :
    AsymDep Feas ↔ AsymDepBounded 1 Feas :=
  ⟨fun h => ⟨fun g s hF => by have := h.1 g s hF; omega, h.2⟩,
   fun h => ⟨fun g s hF => by have := h.1 g s hF; omega, h.2⟩⟩

-- LEY DE ASIMETRÍA ACOTADA, para todo c finito (c > 0 sólo se usa en el comentario: con
-- c = 0 la tesis es aún más fuerte). Sin elección.
--  (i)  el bueno puede (g, 0) con g ARBITRARIO: bien ilimitado sin mal;
--  (ii) el malvado NO puede (0, s) con s > 0: no hay mal sin portador;
--  (iii) el mal está acotado por la capacidad: s ≤ c·g, luego ningún nivel factible
--       supera c·g, y el malvado no puede obtener mal ilimitado con bien acotado:
--       para cada G, todo (g, s) factible con g ≤ G tiene s ≤ c·G;
--  (iv) por tanto la simetría de Law falla para c = 1, y su análogo escalado falla
--       para todo c: no existe para cada n un factible con c·g + n ≤ s, n ≥ 1.
theorem law_asymmetry_bounded (c : Nat) (Feas : Nat → Nat → Prop)
    (h : AsymDepBounded c Feas) :
    (∀ g, Feas g 0) ∧
    (∀ s, 0 < s → ¬ Feas 0 s) ∧
    (∀ G g s, g ≤ G → Feas g s → s ≤ c * G) ∧
    ¬ (∀ n, ∃ g s, Feas g s ∧ c * g + n ≤ s ∧ 0 < n) :=
  ⟨h.2,
   fun s hs hF => by have := h.1 0 s hF; simp at this; omega,
   fun G g s hgG hF => Nat.le_trans (h.1 g s hF) (Nat.mul_le_mul_left c hgG),
   fun hS => match hS 1 with
     | ⟨g, s, hF, hle, _⟩ => by have := h.1 g s hF; omega⟩

-- Con c = 1 recupera la retractación de Law.
theorem law_asymmetry_bounded_law (Feas : Nat → Nat → Prop) (h : AsymDepBounded 1 Feas) :
    ¬ LawSymmetry Feas :=
  law_symmetry_retracts Feas ((asymdep_is_bounded_one Feas).2 h)

-- Foot (§165) da la cota c = 1 (sin elección).
theorem foot_gives_bounded (Feas : Nat → Nat → Prop) (F : FootCorpus Feas)
    (h0 : ∀ g, Feas g 0) : AsymDepBounded 1 Feas :=
  ⟨fun g s hF => by have := functional_value_gives_asymdep.1 g s (F.evilIsDefect g s hF); omega,
   h0⟩

-- MUTANTE 1 (Feas 0 s permitido: mal sin portador): Feas ≡ True no es acotada para
-- NINGÚN c, y el mal gana sin límite con bien nulo.
theorem bounded_mutant_bearerless (c : Nat) :
    ¬ AsymDepBounded c (fun _ _ => True) ∧
    ∀ n, ∃ g s, (fun _ _ => True : Nat → Nat → Prop) g s ∧ c * g + n ≤ s ∧ g = 0 :=
  ⟨fun h => by have := h.1 0 1 trivial; simp at this,
   fun n => ⟨0, n, trivial, by simp, rfl⟩⟩

-- MUTANTE 2 (c no acotado: disvalor infinito por capacidad finita): FeasU g s := 0 < g ∨
-- s = 0. Respeta "no hay mal sin portador" (¬FeasU 0 s, s > 0) y "bien sin mal", pero
-- con g = 1 admite TODO s; no es acotada para ningún c y la asimetría cae.
def FeasU (g s : Nat) : Prop := 0 < g ∨ s = 0

theorem bounded_mutant_unbounded_c :
    (∀ s, 0 < s → ¬ FeasU 0 s) ∧ (∀ g, FeasU g 0) ∧
    (∀ c, ¬ AsymDepBounded c FeasU) ∧
    (∀ c n, ∃ g s, FeasU g s ∧ c * g + n ≤ s ∧ g = 1) :=
  ⟨fun s hs h => by unfold FeasU at h; omega,
   fun _ => Or.inr rfl,
   fun c h => by have := h.1 1 (c + 1) (Or.inl Nat.one_pos); omega,
   fun c n => ⟨1, c + n, Or.inl Nat.one_pos, by omega, rfl⟩⟩

-- CONSISTENTE no trivial: FeasFun (teoría funcional) es acotada con c = 1 (y con todo c ≥ 1).
theorem bounded_consistent (c : Nat) (hc : 1 ≤ c) : AsymDepBounded c FeasFun :=
  ⟨fun g s hF => by
     have h1 := functional_value_gives_asymdep.1 g s hF
     have h2 : g ≤ c * g := by
       have := Nat.mul_le_mul_right g hc
       simpa using this
     omega,
   functional_value_gives_asymdep.2⟩

-- PRECIO de negarla (clásico): ¬AsymDepBounded c ⇒ o bien algún nivel factible tiene
-- más de c·g de mal (con g = 0: MAL SIN PORTADOR; con g > 0: exceso sobre la capacidad),
-- o algún nivel de bien es infactible sin mal.
theorem bounded_denial_price (c : Nat) (Feas : Nat → Nat → Prop)
    (h : ¬ AsymDepBounded c Feas) :
    (∃ g s, Feas g s ∧ c * g < s) ∨ ∃ g, ¬ Feas g 0 :=
  Classical.byCases
    (fun (h0 : ∀ g, Feas g 0) => Or.inl (Classical.byContradiction fun hn =>
      h ⟨fun g s hF => Classical.byContradiction fun hl =>
        hn ⟨g, s, hF, Nat.lt_of_not_le hl⟩, h0⟩))
    (fun h0 => Or.inr (Classical.byContradiction fun hn =>
      h0 fun g => Classical.byContradiction fun hg => hn ⟨g, hg⟩))

-- Negarla para TODO c finito (manteniendo bien sin mal) = disvalor ilimitado por capacidad
-- finita: para cada c hay un factible con s > c·g (clásico).
theorem unbounded_denial_price (Feas : Nat → Nat → Prop) (h0 : ∀ g, Feas g 0)
    (h : ∀ c, ¬ AsymDepBounded c Feas) : ∀ c, ∃ g s, Feas g s ∧ c * g < s := fun c =>
  match bounded_denial_price c Feas (h c) with
  | Or.inl e => e
  | Or.inr ⟨g, hg⟩ => (hg (h0 g)).elim

theorem bounded_sheet_v319 :
    type_of% law_asymmetry_bounded ∧ type_of% bounded_mutant_bearerless ∧
    type_of% bounded_mutant_unbounded_c ∧ type_of% bounded_consistent ∧
    type_of% bounded_denial_price ∧ type_of% unbounded_denial_price ∧
    type_of% foot_gives_bounded ∧ type_of% abyss_theorem_v319 :=
  ⟨law_asymmetry_bounded, bounded_mutant_bearerless, bounded_mutant_unbounded_c,
   bounded_consistent, bounded_denial_price, unbounded_denial_price, foot_gives_bounded,
   abyss_theorem_v319⟩

-- ============================================================
-- 168. TEOREMA "BARRA LIBRE" (Ivan t3437u)
-- ============================================================
-- El naturalismo de barra libre lo quiere TODO a la vez: fundamentación física bien
-- fundada, contingencia universal de lo físico, explicación física local (LocalPSR),
-- azar con portador físico (nChance, Papineau), fiabilidad inductiva (§150), ZAB1 y
-- natExhausts (Oppy).
structure OpenBarNaturalism (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) : Prop where
  wf : WellFounded (inducedSG M w0)
  contingency : STCont M w0 ST ∧ ST w0 st
  stprem : STPrem M w0 ST st
  localPSR : LocalPSR M w0 ST
  a3 : M.AxA3
  nChance : ChanceNeedsST M w0 ST Chancy
  induction : InductiveReliability p dec n k
  hk : k + 2 ≤ n
  zab1 : ZAB1 M w0
  natExhausts : OppyCorpus M w0 ST
  -- PUENTE declarado (§165) incluido como pieza explícita: la medida fiable tiene portador.
  measureBorne : MeasureBorne M w0 p (2 ^ n)

-- INCONSISTENCIA. Esta prueba sólo usa el Núcleo 1 (vía `tenaza_naturalist`).
theorem open_bar_inconsistent (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (Chancy : (M.D → Prop) → Prop) (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat)
    (B : OpenBarNaturalism M w0 ST st Chancy p dec n k) : False :=
  tenaza_naturalist M w0 ST st B.wf B.localPSR B.contingency.1 B.contingency.2

-- NÚCLEO 1 (Tenaza): {WF, contingencia, LocalPSR} ⊢ ⊥. Para él son redundantes
-- STPrem, A3, nChance, inducción, ZAB1, natExhausts y el PUENTE.
theorem open_bar_core (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (hWF : WellFounded (inducedSG M w0)) (hC : STCont M w0 ST ∧ ST w0 st)
    (hL : LocalPSR M w0 ST) : False :=
  tenaza_naturalist M w0 ST st hWF hL hC.1 hC.2

-- SEGUNDO NÚCLEO (sin WF ni LocalPSR), CONDICIONAL al PUENTE `MeasureBorne`:
-- inducción + natExhausts + A3 + STPrem + PUENTE ⊢ ⊥. Aquí la inducción SÍ trabaja.
theorem open_bar_second_core (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) (hk : k + 2 ≤ n)
    (hR : InductiveReliability p dec n k) (O : OppyCorpus M w0 ST) (h3 : M.AxA3)
    (hST : STPrem M w0 ST st) (hB : MeasureBorne M w0 p (2 ^ n)) : False :=
  naturalist_selector_no_bearer M w0 ST st O h3 hST (hB (reliable_not_inv p dec n k hk hR))

-- ZAB1 es vacua donde no hay seres necesarios (débiles).
theorem zab1_of_no_necC (M : Model) (w0 : M.W) (h : ∀ x, ¬ M.NecExConstructive w0 x) :
    ZAB1 M w0 :=
  ⟨⟨fun x hx => (h x hx).elim, fun x hx => (h x hx).elim⟩, fun x hx => (h x hx).elim⟩

theorem carroll_no_necC : ∀ x, ¬ M_Carroll_Local.NecExConstructive .w0 x :=
  fun _ hx => hx.2 .w1 trivial (fun e => e)

theorem brute_no_necC : ∀ x, ¬ M_BruteWF.NecExConstructive .w0 x :=
  fun _ hx => hx.2 .w1 trivial (fun e => e)

-- Modelo sin contingencia: un único individuo físico NECESARIO, sin fundamentación.
def M_NecPhys : Model where
  W := W2
  R := fun _ _ => True
  D := Unit
  E := fun _ _ => True
  G := fun _ _ _ => False

def ST_unit : W2 → Unit → Prop := fun _ _ => True
def ChUnit : (Unit → Prop) → Prop := fun X => ∃ x, X x ∧ ST_unit .w0 x

theorem necphys_no_cont : ∀ v y, ¬ M_NecPhys.Cont v y :=
  fun _ _ ⟨_, _, _, hn⟩ => hn trivial

-- MINIMALIDAD del Núcleo 1: quitar CADA una de sus tres piezas deja un modelo
-- consistente (que además satisface nChance, inducción, ZAB1 y natExhausts).
theorem open_bar_minimal :
    -- sin WF: Carroll (regreso descendente)
    (STCont M_Carroll_Local .w0 ST_all ∧ ST_all .w0 (0 : Nat) ∧ LocalPSR M_Carroll_Local .w0 ST_all ∧
      ChanceNeedsST M_Carroll_Local .w0 ST_all ChAll ∧ InductiveReliability pOrder (fun _ => 0) 2 0 ∧
      ZAB1 M_Carroll_Local .w0 ∧ OppyCorpus M_Carroll_Local .w0 ST_all ∧
      ¬ WellFounded (inducedSG M_Carroll_Local .w0)) ∧
    -- sin LocalPSR: hechos brutos individuales
    (WellFounded (inducedSG M_BruteWF .w0) ∧ STCont M_BruteWF .w0 ST_all ∧ ST_all .w0 (0 : Nat) ∧
      ChanceNeedsST M_BruteWF .w0 ST_all ChAll ∧ InductiveReliability pOrder (fun _ => 0) 2 0 ∧
      ZAB1 M_BruteWF .w0 ∧ OppyCorpus M_BruteWF .w0 ST_all ∧ ¬ LocalPSR M_BruteWF .w0 ST_all) ∧
    -- sin contingencia: lo físico es necesario (estado inicial necesario de Oppy)
    (WellFounded (inducedSG M_NecPhys .w0) ∧ LocalPSR M_NecPhys .w0 ST_unit ∧
      ChanceNeedsST M_NecPhys .w0 ST_unit ChUnit ∧ InductiveReliability pOrder (fun _ => 0) 2 0 ∧
      ZAB1 M_NecPhys .w0 ∧ OppyCorpus M_NecPhys .w0 ST_unit ∧
      ¬ (STCont M_NecPhys .w0 ST_unit ∧ ST_unit .w0 ())) :=
  ⟨⟨fun y _ => carroll_all_cont y, trivial, carroll_local_consistent.1.locPSR, fun _ h => h,
     induction_mutants.1, zab1_of_no_necC _ _ carroll_no_necC, ⟨fun _ _ _ _ _ => trivial⟩,
     carroll_local_not_wellfounded⟩,
   ⟨tenaza_mut_LocalPSR.1, tenaza_mut_LocalPSR.2.2.1, trivial, fun _ h => h, induction_mutants.1,
     zab1_of_no_necC _ _ brute_no_necC, ⟨fun _ _ h _ _ => h.elim⟩, tenaza_mut_LocalPSR.2.2.2.1⟩,
   ⟨⟨fun y => Acc.intro y fun _ ⟨_, _, h, _⟩ => h.elim⟩,
     fun y _ hc => (necphys_no_cont _ y hc).elim, fun _ h => h, induction_mutants.1,
     ⟨⟨fun _ _ _ _ _ => trivial, fun _ _ _ ⟨y, hy⟩ hAll => (necphys_no_cont _ y (hAll y hy)).elim⟩,
      fun _ _ _ _ _ ⟨y, hy⟩ hAll => (necphys_no_cont _ y (hAll y hy)).elim⟩,
     ⟨fun _ _ h => h.elim⟩, fun h => necphys_no_cont _ () (h.1 () trivial)⟩⟩

-- (Corrección t3438u) La minimalidad NO se afirma de la conjunción completa (la Tenaza
-- sola da ⊥). `open_bar_minimal` es la minimalidad del NÚCLEO 1 = {WF, contingencia
-- (STCont ∧ ST st), LocalPSR}: quitar cualquiera deja un modelo consistente.
theorem core1_minimal : type_of% open_bar_minimal := open_bar_minimal

-- NÚCLEO 2 = {inducción fiable (k+2 ≤ n), natExhausts, A3, STPrem, PUENTE MeasureBorne}.
-- `open_bar_second_core` lo da ⊥. nChance NO hace falta (natExhausts basta); ZAB1 es
-- redundante en ambos núcleos. Minimalidad: un modelo por pieza quitada.

-- Modelo ancla: D = Bool; `true` necesario, `false` contingente; true funda Cont.
def E_anchor : W2 → Bool → Prop
  | .w0, _ => True
  | .w1, b => b = true

def M_Anchor : Model where
  W := W2
  R := fun _ _ => True
  D := Bool
  E := E_anchor
  G := fun w X Y => w = .w0 ∧ (∀ z, X z ↔ z = true) ∧ (∀ z, Y z → z = false) ∧ ∃ y, Y y

def ST_false : W2 → Bool → Prop := fun _ b => b = false
def ST_bool : W2 → Bool → Prop := fun _ _ => True

theorem anchor_cont_iff (z : Bool) : M_Anchor.Cont .w0 z ↔ z = false := by
  cases z
  · exact ⟨fun _ => rfl, fun _ => ⟨trivial, .w1, trivial, fun h => Bool.noConfusion h⟩⟩
  · exact ⟨fun ⟨_, v, _, hn⟩ => by cases v <;> exact (hn (by first | exact trivial | exact rfl)).elim,
      fun h => Bool.noConfusion h⟩

theorem anchor_a3 : M_Anchor.AxA3 := fun w X Y ⟨hw, hX, hY, hne⟩ => by
  subst hw
  exact ⟨⟨true, (hX true).2 rfl⟩, fun _ _ => trivial, fun _ _ => trivial,
    fun x hx hy => by have h1 := (hX x).1 hx; have h2 := hY x hy; rw [h1] at h2; exact Bool.noConfusion h2⟩

theorem anchor_bearer : ∃ X, M_Anchor.G .w0 X (M_Anchor.Cont .w0) :=
  ⟨fun z => z = true, rfl, fun _ => Iff.rfl, fun z h => (anchor_cont_iff z).1 h,
   ⟨false, (anchor_cont_iff false).2 rfl⟩⟩

theorem anchor_stprem : STPrem M_Anchor .w0 ST_false false :=
  ⟨fun x hx => ⟨trivial, fun _ h => by rw [hx] at h; exact h⟩, (anchor_cont_iff false).2 rfl⟩

-- Con ST = todo, ningún st cumple STPrem (lo necesario físico no depende del contingente).
theorem anchor_no_stprem (st : Bool) : ¬ STPrem M_Anchor .w0 ST_bool st := fun ⟨hD, hC⟩ => by
  have hst := (anchor_cont_iff st).1 hC
  subst hst
  exact Bool.noConfusion ((hD true trivial).2 .w1 rfl)

-- Modelo de autofundamentación (viola A3): G w X Y := X = Y extensionalmente.
def M_SelfG : Model where
  W := W2
  R := fun _ _ => True
  D := Nat
  E := E_hume
  G := fun _ X Y => ∀ z, X z ↔ Y z

theorem selfg_stprem : STPrem M_SelfG .w0 ST_all (0 : Nat) :=
  ⟨fun _ _ => ⟨trivial, fun v h => by cases v <;> exact h⟩, ⟨trivial, .w1, trivial, fun h => h⟩⟩

theorem core2_minimal :
    -- sin PUENTE: Carroll (inducción, natExhausts, A3, STPrem)
    (InductiveReliability pOrder (fun _ => 0) 2 0 ∧ OppyCorpus M_Carroll_Local .w0 ST_all ∧
      M_Carroll_Local.AxA3 ∧ STPrem M_Carroll_Local .w0 ST_all (0 : Nat) ∧
      ¬ MeasureBorne M_Carroll_Local .w0 pOrder (2 ^ 2)) ∧
    -- sin inducción: Carroll con medida uniforme (el PUENTE vale vacuamente)
    (¬ InductiveReliability (fun _ => 1) (fun _ => 0) 2 0 ∧ OppyCorpus M_Carroll_Local .w0 ST_all ∧
      M_Carroll_Local.AxA3 ∧ STPrem M_Carroll_Local .w0 ST_all (0 : Nat) ∧
      MeasureBorne M_Carroll_Local .w0 (fun _ => 1) (2 ^ 2)) ∧
    -- sin natExhausts: portador necesario NO físico (ancla)
    (InductiveReliability pOrder (fun _ => 0) 2 0 ∧ ¬ OppyCorpus M_Anchor .w0 ST_false ∧
      M_Anchor.AxA3 ∧ STPrem M_Anchor .w0 ST_false false ∧ MeasureBorne M_Anchor .w0 pOrder (2 ^ 2)) ∧
    -- sin STPrem: portador necesario FÍSICO (estado inicial necesario de Oppy)
    (InductiveReliability pOrder (fun _ => 0) 2 0 ∧ OppyCorpus M_Anchor .w0 ST_bool ∧
      M_Anchor.AxA3 ∧ (∀ st, ¬ STPrem M_Anchor .w0 ST_bool st) ∧
      MeasureBorne M_Anchor .w0 pOrder (2 ^ 2)) ∧
    -- sin A3: autofundamentación física
    (InductiveReliability pOrder (fun _ => 0) 2 0 ∧ OppyCorpus M_SelfG .w0 ST_all ∧
      ¬ M_SelfG.AxA3 ∧ STPrem M_SelfG .w0 ST_all (0 : Nat) ∧ MeasureBorne M_SelfG .w0 pOrder (2 ^ 2)) :=
  ⟨⟨induction_mutants.1, ⟨fun _ _ _ _ _ => trivial⟩, fin_psr_not_enough.2.2.1,
     ⟨fun _ _ => ⟨trivial, fun v h => by cases v <;> exact h⟩, carroll_all_cont 0⟩,
     papineau_survivor.2⟩,
   ⟨induction_mutants.2, ⟨fun _ _ _ _ _ => trivial⟩, fin_psr_not_enough.2.2.1,
     ⟨fun _ _ => ⟨trivial, fun v h => by cases v <;> exact h⟩, carroll_all_cont 0⟩,
     fun h => (h fun _ _ _ _ _ _ => rfl).elim⟩,
   ⟨induction_mutants.1, fun O => Bool.noConfusion (O.natExhausts _ _ anchor_bearer.choose_spec true
       ((anchor_bearer.choose_spec.2.1 true).2 rfl)),
     anchor_a3, anchor_stprem, fun _ => anchor_bearer⟩,
   ⟨induction_mutants.1, ⟨fun _ _ _ _ _ => trivial⟩, anchor_a3, anchor_no_stprem,
     fun _ => anchor_bearer⟩,
   ⟨induction_mutants.1, ⟨fun _ _ _ _ _ => trivial⟩,
     fun h3 => match (h3 .w0 (fun _ => False) (fun _ => False) (fun _ => Iff.rfl)).1 with
       | ⟨_, h⟩ => h,
     selfg_stprem, fun _ => ⟨M_SelfG.Cont .w0, fun _ => Iff.rfl⟩⟩⟩

-- DOBLE REFUTACIÓN: sin WF sigue ⊥ por el Núcleo 2; sin inducción sigue ⊥ por el Núcleo 1.
-- HONESTIDAD: la rama sin WF depende del PUENTE `MeasureBorne` (sin él, `papineau_survivor`).
theorem open_bar_doubly_refuted (M : Model) (w0 : M.W) (ST : M.W → M.D → Prop) (st : M.D)
    (p : Nat → Nat) (dec : Nat → Nat) (n k : Nat) :
    -- todo menos WF (y menos LocalPSR/contingencia): Núcleo 2
    (InductiveReliability p dec n k → k + 2 ≤ n → OppyCorpus M w0 ST → M.AxA3 →
      STPrem M w0 ST st → MeasureBorne M w0 p (2 ^ n) → False) ∧
    -- todo menos inducción (y menos PUENTE): Núcleo 1
    (WellFounded (inducedSG M w0) → STCont M w0 ST ∧ ST w0 st → LocalPSR M w0 ST → False) :=
  ⟨fun hR hk O h3 hST hB => open_bar_second_core M w0 ST st p dec n k hk hR O h3 hST hB,
   fun hWF hC hL => open_bar_core M w0 ST st hWF hC hL⟩

-- INDEPENDENCIA: los núcleos son DISJUNTOS como conjuntos de piezas, y ninguno se sigue
-- del otro menos una pieza: el modelo de Carroll satisface Núcleo 1 − {WF} y
-- Núcleo 2 − {PUENTE} a la vez. Relación lógica declarada: STPrem ⊢ STCont
-- (`st_implies_cont_derived`), así que la contingencia es tema común, no pieza común.
theorem cores_independent :
    (STCont M_Carroll_Local .w0 ST_all ∧ ST_all .w0 (0 : Nat) ∧ LocalPSR M_Carroll_Local .w0 ST_all) ∧
    (InductiveReliability pOrder (fun _ => 0) 2 0 ∧ OppyCorpus M_Carroll_Local .w0 ST_all ∧
      M_Carroll_Local.AxA3 ∧ STPrem M_Carroll_Local .w0 ST_all (0 : Nat)) ∧
    ¬ WellFounded (inducedSG M_Carroll_Local .w0) ∧ ¬ MeasureBorne M_Carroll_Local .w0 pOrder (2 ^ 2) :=
  ⟨⟨open_bar_minimal.1.1, trivial, open_bar_minimal.1.2.2.1⟩,
   ⟨core2_minimal.1.1, core2_minimal.1.2.1, core2_minimal.1.2.2.1, core2_minimal.1.2.2.2.1⟩,
   carroll_local_not_wellfounded, papineau_survivor.2⟩

theorem open_bar_sheet :
    type_of% open_bar_inconsistent ∧ type_of% open_bar_core ∧ type_of% open_bar_second_core ∧
    type_of% core1_minimal ∧ type_of% core2_minimal ∧ type_of% open_bar_doubly_refuted ∧
    type_of% cores_independent :=
  ⟨open_bar_inconsistent, open_bar_core, open_bar_second_core, core1_minimal, core2_minimal,
   open_bar_doubly_refuted, cores_independent⟩

-- ============================================================
-- 169. TABLA `#print axioms` v3.19 (Lean 4.36.0, teoremas de §165–§168)
-- ============================================================
--   carroll_no_total_bearer                  CLÁSICO (propext, Classical.choice, Quot.sound)
--   carroll_reliability_price                CLÁSICO (propext, Classical.choice, Quot.sound)
--   carroll_reliability_consistent           SIN ELECCIÓN (propext, Quot.sound)
--   papineau_retracts                        SIN ELECCIÓN (propext, Quot.sound)
--   papineau_survivor                        SIN ELECCIÓN (propext, Quot.sound)
--   foot_law_incompatible                    SIN ELECCIÓN (propext, Quot.sound)
--   foot_asymdep_denial_price                CLÁSICO (propext, Classical.choice, Quot.sound)
--   foot_consistent_mutant                   SIN ELECCIÓN (propext, Quot.sound)
--   retraction_sheet_v319                    CLÁSICO (propext, Classical.choice, Quot.sound)
--   abyss_theorem_v319                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   asymdep_is_bounded_one                   SIN ELECCIÓN (propext, Quot.sound)
--   law_asymmetry_bounded                    SIN ELECCIÓN (propext, Quot.sound)
--   law_asymmetry_bounded_law                SIN ELECCIÓN (propext, Quot.sound)
--   foot_gives_bounded                       SIN ELECCIÓN (propext, Quot.sound)
--   bounded_mutant_bearerless                SIN ELECCIÓN (propext, Quot.sound)
--   bounded_mutant_unbounded_c               SIN ELECCIÓN (propext, Quot.sound)
--   bounded_consistent                       SIN ELECCIÓN (propext, Quot.sound)
--   bounded_denial_price                     CLÁSICO (propext, Classical.choice, Quot.sound)
--   unbounded_denial_price                   CLÁSICO (propext, Classical.choice, Quot.sound)
--   bounded_sheet_v319                       CLÁSICO (propext, Classical.choice, Quot.sound)
--   open_bar_inconsistent                    CONSTRUCTIVO (0 axiomas)
--   open_bar_core                            CONSTRUCTIVO (0 axiomas)
--   open_bar_second_core                     SIN ELECCIÓN (propext, Quot.sound)
--   zab1_of_no_necC                          CONSTRUCTIVO (0 axiomas)
--   carroll_no_necC                          CONSTRUCTIVO (0 axiomas)
--   brute_no_necC                            CONSTRUCTIVO (0 axiomas)
--   necphys_no_cont                          CONSTRUCTIVO (0 axiomas)
--   open_bar_minimal                         SIN ELECCIÓN (propext, Quot.sound)
--   core1_minimal                            SIN ELECCIÓN (propext, Quot.sound)
--   anchor_cont_iff                          CONSTRUCTIVO (0 axiomas)
--   anchor_a3                                CONSTRUCTIVO (0 axiomas)
--   anchor_bearer                            CONSTRUCTIVO (0 axiomas)
--   anchor_stprem                            CONSTRUCTIVO (0 axiomas)
--   anchor_no_stprem                         CONSTRUCTIVO (0 axiomas)
--   selfg_stprem                             CONSTRUCTIVO (0 axiomas)
--   core2_minimal                            CLÁSICO (propext, Classical.choice, Quot.sound)
--   open_bar_doubly_refuted                  SIN ELECCIÓN (propext, Quot.sound)
--   cores_independent                        CLÁSICO (propext, Classical.choice, Quot.sound)
--   open_bar_sheet                           CLÁSICO (propext, Classical.choice, Quot.sound)
-- Ningún axioma propio; ningún sorry.

-- ============================================================
-- 170. TABLA "BELL" CORREGIDA v3.19 (comentario; sin código nuevo)
-- ============================================================
-- NOTA: esta tabla SUSTITUYE a la tabla comentada de §162 (que queda intacta como
-- texto heredado). Correcciones: encabezado "Cartel:" (no "Vergüenza:"); rigidez en UNA
-- sola fila; columnas v3.19 añadidas.
-- Refugio / salida      | Precio v3.18 (teorema)                    | Cartel: tesis propia que retracta          | v3.19 (teorema)                     | Retracta: cita (v3.19)                 | Estado
-- empate (tie_survivor) | induction_trilemma, induction_needs_      | (I) fiabilidad inductiva; (II) selección   | carroll_reliability_price,          | Carroll 2018 p. 14 (asume II);         | ALTA para el naturalista metafísico;
--                       | borne_selector, mdl_pincer                | objetiva sin portador; (III) natExhausts   | papineau_retracts, open_bar_second_ | Papineau SEP 2020 (condicional al      | empate de VEROSIMILITUD irreducible;
--                       |                                           |                                            | core, core2_minimal                 | PUENTE MeasureBorne)                   | PUENTE medida↔portador declarado
-- tercer cuerno         | reliable_prefers_order                    | igual que la fila anterior                 | igual                               | igual                                  | agencia INTENCIONAL no probada
-- ¬AsymDep              | functional_value_gives_asymdep,           | mal primario sin función frustrada         | law_asymmetry_bounded (todo c       | Foot 2001 pp. 5, 27, 33 (fuentes       | MEDIA; negarla = mal sin portador o
--                       | asymdep_denial_needs_primary_evil         |                                            | finito), bounded_denial_price,      | secundarias): foot_law_incompatible    | disvalor ilimitado por capacidad
--                       |                                           |                                            | unbounded_denial_price              |                                        | finita; PUENTE "capacidad = bien"
-- regreso (Bliss/Hume)  | hume_no_total_bearer,                     | inducción fiable sin portador; Hume acepta | open_bar_core (Núcleo 1)            | Hume (§118), sin cita nueva            | sube para el no humeano; para Hume
--                       | regress_induction_price                   | el escepticismo (es su tesis)              |                                     |                                        | sigue consistente
-- ramificado (Schmid–M.)| branching_alone_insufficient,             | ¬WF + ¬recombinación causal                | —                                   | sin cita: PUENTE                       | media
--                       | branching_price                           |                                            |                                     |                                        |
-- rigidez               | qualitative_twins_not_rigid,              | gemelos cualitativos ⇒ no rígido; rígido   | —                                   | sin cita: PUENTE                       | SIGUE BARATA sin gemelos cualitativos
--   (rigid_survivor /   | rigid_requires_haecceity; medida cero     | exige hecceidades primitivas               |                                     |                                        | (MRig); medida cero NO (Erdős–Rényi)
--    hecceidad)         | NO lograda                                |                                            |                                     |                                        |
-- "físico" etiqueta /   | oppy_full_price                           | estado inicial necesario sin criterio      | core2_minimal (sin STPrem:          | Oppy OPPUBR (§154)                     | etiqueta: alta; Oppy completo:
--   Oppy completo       |                                           | físico + medida que prefiere el orden      | portador físico necesario)          |                                        | media-alta, consistente
-- Dasgupta              | dasgupta_is_A2 (DEFINICIONAL)             | ninguna: sube al piso 2                    | —                                   | Dasgupta 2016 (§137)                   | definicional, declarado
-- ¬WF / raíz contingente| pearl_unified                             | el todo queda INDETERMINADO                | open_bar_core, core1_minimal        | Carroll 2018 p. 14 (contingencia)      | unicidad = NUESTRA premisa Nec
-- MDL / Solomonoff      | mdl_pincer, pointing_cost                 | sin prior de compresión: ley ≯ tabla       | —                                   | —                                      | Dawkins: c_ag constante es PREMISA
-- Spinoza / Rowe        | spinoza_rowe_collapse, spinoza_pincer     | ley impersonal determinista ⇒ ¬Cont w0     | —                                   | Carroll 2018 p. 14; Hume 12.28         | SIMÉTRICO con el teísta determinado
-- empate de óptimos     | tie_breaks_equivariance,                  | ateo: parámetro arbitrario + selección     | —                                   | —                                      | residuo SIMÉTRICO; el teísta paga
--                       | tie_no_contrastive                        | bruta; teísta: agencia libre primitiva     |                                     |                                        | una premisa explícita
-- barra libre (todo)    | —                                         | —                                          | open_bar_inconsistent,              | Carroll, Papineau, Oppy (arriba)       | REFUTADO (dos núcleos disjuntos;
--                       |                                           |                                            | open_bar_doubly_refuted             |                                        | rama sin WF condicional al PUENTE)
-- Ninguna renuncia es inconsistente; cada naturalismo consistente paga un cartel nombrado.
