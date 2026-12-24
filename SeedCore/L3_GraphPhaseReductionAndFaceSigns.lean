import SeedCore.L3_BondTransferAndWeightedLaplacian
import SeedCore.L2_Memory240
import Mathlib.Analysis.Complex.Circle
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi

/-!
# Fala 31B · L3 · Cechowanie i kombinatoryka znaków

R113 dotyczy faz na grafie przy jawnych hipotezach o transporcie.
R114, R115 i R117 dotyczą znaków, iloczynów na ścianach i zliczania.
Dla R115 dodajemy sześć cięciw B32 i geometryczny test w jednym węźle.
Te wnioski nie określają dynamiki. Iloczyn znaków z wkładem wierzchołków
należy odróżniać od holonomii samych łączy.
-/

set_option autoImplicit false

/-!
## R113 · Dwie redukcje faz na grafie

W pierwszej części zmieniamy lokalne ramy i razem z nimi transport. W drugiej
transport jest ustalony, a fazy spinorów ogranicza zerowy prąd na łączach.
Na okresowej siatce 6 × 4 × 10 wyprowadzamy 2^239 przygotowań przy przypiętym
początku. Dodatkowe utożsamienie miejsc według etykiety wymaga stałości ramy
na włóknach etykiety. Żaden wynik nie zakłada równania ruchu ani energii pola.
-/

noncomputable section

namespace SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase

open SimpleGraph
open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry SeedCore.L2_Memory240

variable {V : Type*} {G T : SimpleGraph V} {x y z : V}

/-! ### R113 · Transport U(1) i iloczyny po spacerach -/

/-- R113. Łącze skierowane od x do y przenosi fazę z x do y.
Odwrócenie kierunku odwraca element okręgu jednostkowego. -/
structure Connection (G : SimpleGraph V) where
  link : ∀ {x y : V}, G.Adj x y → Circle
  reverse : ∀ {x y : V} (e : G.Adj x y), link e.symm = (link e)⁻¹

theorem connection_ext {U W : Connection G}
    (h : ∀ {x y : V} (e : G.Adj x y), U.link e = W.link e) : U = W := by
  cases U
  cases W
  congr 1
  funext x y e
  exact h e

/-- R113. Faza spinora w x zmienia się przez mnożenie przez g x. -/
def gauge (U : Connection G) (g : V → Circle) : Connection G where
  link {x y} e := (g x)⁻¹ * U.link e * g y
  reverse := by
    intro x y e
    rw [U.reverse e, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

theorem gauge_comp (U : Connection G) (g f : V → Circle) :
    gauge (gauge U g) f = gauge U (fun x => g x * f x) := by
  apply connection_ext
  intro x y e
  simp only [gauge, mul_inv_rev, mul_assoc]

/-- R113. Iloczyn wzdłuż kolejnych skierowanych krawędzi spaceru, z krotnościami. -/
def walkProduct (U : Connection G) (p : G.Walk x y) : Circle :=
  (p.darts.map (fun d => U.link d.adj)).prod

theorem walkProduct_cons (U : Connection G) (e : G.Adj x y) (p : G.Walk y z) :
    walkProduct U (.cons e p) = U.link e * walkProduct U p := rfl

theorem walkProduct_append (U : Connection G) (p : G.Walk x y) (q : G.Walk y z) :
    walkProduct U (p.append q) = walkProduct U p * walkProduct U q := by
  simp only [walkProduct, Walk.darts_append, List.map_append, List.prod_append]

theorem walkProduct_gauge (U : Connection G) (g : V → Circle) (p : G.Walk x y) :
    walkProduct (gauge U g) p = (g x)⁻¹ * walkProduct U p * g y := by
  induction p with
  | nil => simp [walkProduct]
  | cons e p ih =>
    rw [walkProduct_cons, walkProduct_cons, ih]
    simp only [gauge, mul_assoc, mul_inv_cancel_left]

/-- R113. Na każdym zamkniętym spacerze, także z powtórzeniami, fazy końców się znoszą. -/
theorem loop_invariant (U : Connection G) (g : V → Circle) (p : G.Walk x x) :
    walkProduct (gauge U g) p = walkProduct U p := by
  rw [walkProduct_gauge, mul_comm _ (g x), mul_inv_cancel_left]

/-! ### R113 · Drzewo rozpinające i cykle fundamentalne -/

/-- R113. Jedyna prosta droga w drzewie T łącząca dane wierzchołki. -/
def treePath (t : T.IsTree) (x y : V) : T.Walk x y :=
  (t.existsUnique_path x y).exists.choose

theorem treePath_isPath (t : T.IsTree) (x y : V) :
    (treePath t x y).IsPath := (t.existsUnique_path x y).exists.choose_spec

theorem treePath_self (t : T.IsTree) (x : V) : treePath t x x = .nil :=
  (t.existsUnique_path x x).unique (treePath_isPath t x x) .nil

/-- R113. Dla każdej krawędzi drzewa jedna droga od korzenia jest przedłużeniem
drugiej o tę krawędź. Jest to wniosek z acykliczności. -/
theorem treePath_step (t : T.IsTree) (r : V) (e : T.Adj x y) :
    treePath t r y = (treePath t r x).concat e ∨
    treePath t r x = (treePath t r y).concat e.symm := by
  have hx := treePath_isPath t r x
  have hy := treePath_isPath t r y
  by_cases h : x ∈ (treePath t r y).support
  · exact Or.inl (t.isAcyclic.path_concat hx hy e h)
  · have h' := t.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hx hy e h
    exact Or.inr (t.isAcyclic.path_concat hy hx e.symm h')

theorem walkProduct_tree_step (i : T ≤ G) (U : Connection G) (p : T.Walk x y)
    (e : T.Adj y z) :
    walkProduct U ((p.concat e).mapLe i) = walkProduct U (p.mapLe i) * U.link (i e) := by
  rw [Walk.concat_eq_append, Walk.mapLe_append, walkProduct_append]
  change _ * (U.link (i e) * 1) = _
  rw [mul_one]

/-- R113. Odwrotność transportu od korzenia wyznacza cechowanie z wartością 1 w r. -/
def treeGauge (i : T ≤ G) (t : T.IsTree) (r : V) (U : Connection G) (x : V) : Circle :=
  (walkProduct U ((treePath t r x).mapLe i))⁻¹

theorem treeGauge_root (i : T ≤ G) (t : T.IsTree) (r : V) (U : Connection G) :
    treeGauge i t r U r = 1 := by
  rw [treeGauge, treePath_self]
  exact inv_one

/-- R113. Zerowa faza oznacza element 1 grupy U(1). -/
def TrivialOnTree (i : T ≤ G) (U : Connection G) : Prop :=
  ∀ {x y : V} (e : T.Adj x y), U.link (i e) = 1

/-- R113. Jedno cechowanie zeruje jednocześnie wszystkie krawędzie drzewa. -/
theorem treeGauge_trivial (i : T ≤ G) (t : T.IsTree) (r : V) (U : Connection G) :
    TrivialOnTree i (gauge U (treeGauge i t r U)) := by
  intro x y e
  simp only [gauge, treeGauge, inv_inv]
  rcases treePath_step t r e with h | h
  · rw [h, walkProduct_tree_step, mul_inv_cancel]
  · rw [h, walkProduct_tree_step, U.reverse (i e), inv_mul_cancel_right, mul_inv_cancel]

theorem tree_walk_trivial (i : T ≤ G) {U : Connection G} (h : TrivialOnTree i U)
    (p : T.Walk x y) : walkProduct U (p.mapLe i) = 1 := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change U.link (i e) * walkProduct U (p.mapLe i) = 1
    rw [h e, ih, one_mul]

/-- R113. Po przypięciu ramy w korzeniu wybór cechowania jest jednoznaczny. -/
theorem treeGauge_unique (i : T ≤ G) (t : T.IsTree) (r : V) (U : Connection G)
    {g : V → Circle} (hr : g r = 1) (h : TrivialOnTree i (gauge U g)) :
    g = treeGauge i t r U := by
  funext x
  have a := tree_walk_trivial i h (treePath t r x)
  rw [walkProduct_gauge, hr, inv_one, one_mul] at a
  exact eq_inv_of_mul_eq_one_right a

/-- R113. Krawędź x → y, a po niej powrót jedyną prostą drogą w drzewie. -/
def fundamentalLoop (i : T ≤ G) (t : T.IsTree) (e : G.Adj x y) : G.Walk x x :=
  .cons e ((treePath t y x).mapLe i)

/-- R113. Krawędź spoza drzewa tworzy z drogą powrotną rzeczywisty cykl prosty. -/
theorem fundamentalLoop_isCycle (i : T ≤ G) (t : T.IsTree) (e : G.Adj x y)
    (h : ¬T.Adj x y) : (fundamentalLoop i t e).IsCycle := by
  rw [fundamentalLoop, Walk.cons_isCycle_iff, Walk.edges_mapLe_eq_edges]
  exact ⟨(treePath_isPath t y x).mapLe i, fun he => h ((treePath t y x).adj_of_mem_edges he)⟩

/-- R113. Holonomia pętli fundamentalnej jest iloczynem pierwotnych łączy. -/
def holonomy (i : T ≤ G) (t : T.IsTree) (U : Connection G) (e : G.Adj x y) : Circle :=
  walkProduct U (fundamentalLoop i t e)

theorem holonomy_gauge (i : T ≤ G) (t : T.IsTree) (U : Connection G)
    (g : V → Circle) (e : G.Adj x y) :
    holonomy i t (gauge U g) e = holonomy i t U e :=
  loop_invariant U g (fundamentalLoop i t e)

/-- R113. Każde cechowanie zerujące drzewo zostawia na pozostałych łączach
dokładnie holonomie, niezależnie od korzenia i od cechowania wyjściowego. -/
theorem reduced_link (i : T ≤ G) (t : T.IsTree) (U : Connection G)
    {g : V → Circle} (h : TrivialOnTree i (gauge U g)) (e : G.Adj x y) :
    (gauge U g).link e = holonomy i t U e := by
  rw [← holonomy_gauge i t U g e, holonomy, fundamentalLoop, walkProduct_cons,
    tree_walk_trivial i h, mul_one]

/-- R113. Dla dowolnego zadanego drzewa rozpinającego otrzymujemy jedyny
przypięty wybór ram oraz postać wszystkich krawędzi dopełnienia. -/
theorem graph_phase_reduction (i : T ≤ G) (t : T.IsTree) (r : V) (U : Connection G) :
    ∃! g : V → Circle, g r = 1 ∧ TrivialOnTree i (gauge U g) ∧
      ∀ {x y : V} (e : G.Adj x y), ¬T.Adj x y →
        (fundamentalLoop i t e).IsCycle ∧ (gauge U g).link e = holonomy i t U e := by
  have h : TrivialOnTree i (gauge U (treeGauge i t r U)) := treeGauge_trivial i t r U
  refine ⟨treeGauge i t r U, ⟨treeGauge_root i t r U, h, ?_⟩, ?_⟩
  · intro x y e he
    exact ⟨fundamentalLoop_isCycle i t e he, reduced_link i t U h e⟩
  · exact fun _ hg => treeGauge_unique i t r U hg.1 hg.2.1

/-- R113. Na każdym spójnym grafie można też wybrać samo drzewo rozpinające. -/
theorem connected_phase_reduction (hc : G.Connected) (r : V) (U : Connection G) :
    ∃ (T : SimpleGraph V) (i : T ≤ G) (t : T.IsTree) (g : V → Circle),
      g r = 1 ∧ TrivialOnTree i (gauge U g) ∧
      ∀ {x y : V} (e : G.Adj x y), ¬T.Adj x y →
        (fundamentalLoop i t e).IsCycle ∧ (gauge U g).link e = holonomy i t U e := by
  obtain ⟨T, i, t⟩ := hc.exists_isTree_le
  exact ⟨T, i, t, (graph_phase_reduction i t r U).exists⟩

/-! ### R113 · Zupełność i swoboda danych poza drzewem -/

/-- R113. Dla dowolnego spaceru zamkniętego wystarczy pomnożyć holonomie
przebytych krawędzi dopełnienia, zachowując ich kierunek i krotność. -/
theorem loop_factorization [DecidableRel T.Adj] (i : T ≤ G) (t : T.IsTree)
    (U : Connection G) (p : G.Walk x x) :
    walkProduct U p =
      (p.darts.map (fun d => if T.Adj d.fst d.snd then 1 else holonomy i t U d.adj)).prod := by
  let g := treeGauge i t x U
  have h : TrivialOnTree i (gauge U g) := treeGauge_trivial i t x U
  rw [← loop_invariant U g p, walkProduct]
  apply congrArg List.prod
  apply List.map_congr_left
  intro d _
  split
  · next hd => exact h hd
  · exact reduced_link i t U h d.adj

/-- R113. Dwa transporty leżą na tej samej orbicie cechowania. -/
def GaugeEquivalent (U W : Connection G) : Prop :=
  ∃ g : V → Circle, gauge U g = W

/-- R113. Równość holonomii na samym dopełnieniu drzewa jest konieczna
i wystarczająca do przejścia między transportami przez zmianę ram. -/
theorem gauge_iff_holonomies (i : T ≤ G) (t : T.IsTree) (U W : Connection G) :
    GaugeEquivalent U W ↔ ∀ {x y : V} (e : G.Adj x y), ¬T.Adj x y →
      holonomy i t U e = holonomy i t W e := by
  constructor
  · rintro ⟨g, rfl⟩ x y e _
    exact (holonomy_gauge i t U g e).symm
  · intro h
    let r := t.connected.nonempty.some
    let a := treeGauge i t r U
    let b := treeGauge i t r W
    have hu : TrivialOnTree i (gauge U a) := treeGauge_trivial i t r U
    have hw : TrivialOnTree i (gauge W b) := treeGauge_trivial i t r W
    have he : gauge U a = gauge W b := by
      apply connection_ext
      intro x y e
      by_cases ht : T.Adj x y
      · exact (hu ht).trans (hw ht).symm
      · rw [reduced_link i t U hu e, reduced_link i t W hw e, h e ht]
    refine ⟨fun x => a x * (b x)⁻¹, ?_⟩
    rw [← gauge_comp U a (fun x => (b x)⁻¹), he, gauge_comp]
    apply connection_ext
    intro x y e
    simp [gauge]

/-- R113. Równoważnie wolno porównać wszystkie spacery zamknięte w G. -/
theorem gauge_iff_loops (hc : G.Connected) (U W : Connection G) :
    GaugeEquivalent U W ↔ ∀ (x : V) (p : G.Walk x x), walkProduct U p = walkProduct W p := by
  constructor
  · rintro ⟨g, rfl⟩ x p
    exact (loop_invariant U g p).symm
  · obtain ⟨T, i, t⟩ := hc.exists_isTree_le
    intro h
    exact (gauge_iff_holonomies i t U W).mpr fun e _ => h _ (fundamentalLoop i t e)

/-- R113. Dwie orientacje tej samej krawędzi dają wzajemnie odwrotne holonomie. -/
theorem holonomy_reverse (i : T ≤ G) (t : T.IsTree) (U : Connection G) (e : G.Adj x y) :
    holonomy i t U e.symm = (holonomy i t U e)⁻¹ := by
  rw [← reduced_link i t U (treeGauge_trivial i t x U) e.symm,
      ← reduced_link i t U (treeGauge_trivial i t x U) e, Connection.reverse]

/-- R113. Każde przypisanie na dopełnieniu drzewa, zgodne z odwracaniem
orientacji łączy, pochodzi od pewnego transportu. -/
theorem holonomies_realizable (i : T ≤ G) (t : T.IsTree) (C : Connection (G \ T)) :
    ∃ U : Connection G, TrivialOnTree i U ∧
      ∀ {x y : V} (e : (G \ T).Adj x y), holonomy i t U e.1 = C.link e := by
  classical
  let U : Connection G := {
    link := fun {x y} e => if h : T.Adj x y then 1 else C.link ⟨e, h⟩
    reverse := by
      intro x y e
      by_cases h : T.Adj x y
      · rw [dite_eq_left h, dite_eq_left h.symm, inv_one]
      · rw [dite_eq_right h, dite_eq_right (mt Adj.symm h)]
        exact C.reverse ⟨e, h⟩ }
  have ht : TrivialOnTree i U := by
    intro x y e
    exact dite_eq_left e
  refine ⟨U, ht, ?_⟩
  intro x y e
  rw [holonomy, fundamentalLoop, walkProduct_cons, tree_walk_trivial i ht, mul_one]
  exact dite_eq_right e.2

/-- R113. Liczba nieskierowanych łączy dopełnienia dla grafu skończonego.
Zapis addytywny unika obcięcia odejmowania w przypadku drzewa. -/
theorem fundamental_count [Finite V] (i : T ≤ G) (t : T.IsTree) :
    (G \ T).edgeSet.ncard + Nat.card V = G.edgeSet.ncard + 1 := by
  rw [edgeSet_sdiff, ← t.ncard_edgeSet_add_one, ← Nat.add_assoc,
    Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono i)]

/-! ### R113 · B33. Cięciwa i nakładanie dowolnych dwóch par -/

/-- R113 · B33. Kanoniczna kolejność współrzędnych to X, Im C, Re C.
Kwadrat cięciwy zgadza się z obiema postaciami algebraicznymi także dla
nierównych gęstości i par zerowych. -/
theorem chord_gram (u v : SeedPair) :
    ((direction u).1 - (direction v).1)^2 +
      ((direction u).2.1 - (direction v).2.1)^2 +
      ((direction u).2.2 - (direction v).2.2)^2 = chordSq u v ∧
    chordSq u v = (normSq u - normSq v)^2 + scalarInterval u v ∧
    chordSq u v = (normSq u + normSq v)^2 - 4 * ‖hermitian u v‖^2 := by
  refine ⟨?_, chord_interval u v, chord_hermitian u v⟩
  simp only [direction, chordSq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

/-- R113 · B33. Transport x → y działa na pierwszą parę iloczynu Grama,
stąd sprzężenie zespolone łącza. -/
def overlap (a : Circle) (u v : SeedPair) : ℂ := star (a : ℂ) * hermitian u v

/-- R113 · B33. Część urojona to prąd SEED z łączem zwrotnym działającym
na drugą parę. W teście zaniku można go pomnożyć przez niezerową stałą. -/
theorem overlap_current (a : Circle) (u v : SeedPair) :
    (overlap a u v).im =
      SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.seedLinkCurrent
        (star (a : ℂ)) u v :=
  (SeedCore.L3_BondTransferAndWeightedLaplacian.current_gram _ _ _).symm

/-- R113 · B33. Transport jednostkowy nie zmienia modułu nakładania. -/
theorem gram_distance (a : Circle) (u v : SeedPair) (hu : normSq u = 1) (hv : normSq v = 1) :
    4 * ‖overlap a u v‖^2 = 4 - chordSq u v := by
  simpa [overlap, norm_mul] using unit_chord u v hu hv

/-- R113 · B33. Dla par jednostkowych niezerowość nakładania jest równoważna
ścisłemu ograniczeniu kwadratu cięciwy. -/
theorem edge_live_iff (a : Circle) (u v : SeedPair) (hu : normSq u = 1) (hv : normSq v = 1) :
    overlap a u v ≠ 0 ↔ chordSq u v < 4 := by
  have eq := gram_distance a u v hu hv
  constructor
  · intro hn
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
    linarith
  · intro h hn
    rw [hn, norm_zero] at eq
    linarith

theorem hermitian_self (u : SeedPair) : hermitian u u = (normSq u : ℂ) := by
  simp only [hermitian, normSq, Complex.star_def, Complex.conj_mul', Complex.ofReal_add,
    Complex.ofReal_pow]

theorem hermitian_scale (u v : SeedPair) (a b : ℂ) :
    hermitian (a • u) (b • v) = (star a * b) * hermitian u v := by
  simp only [hermitian, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul]
  ring

theorem read_phase (u : SeedPair) (hu : normSq u = 1) (a : ℂ) :
    hermitian u (a • u) = a := by
  have h := hermitian_scale u u 1 a
  simpa [hermitian_self, hu] using h

/-- R113. Dla ramy jednostkowej amplituda względna jest wyznaczona bez wyboru
argumentu liczby zespolonej. Równość odczytów zachowuje skalę. -/
theorem same_ray_phase (u v : SeedPair) (hu : normSq u = 1) :
    ray u = ray v ↔ ‖hermitian u v‖ = 1 ∧ v = hermitian u v • u := by
  rw [ray_iff_phase]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [read_phase u hu a]
    exact ⟨ha, rfl⟩
  · exact fun h => ⟨_, h⟩

/-- R113. Przy ustalonym transporcie pozostaje iloraz faz końcowych. -/
theorem overlap_scale (w : Circle) (u v : SeedPair) (a b : ℂ) :
    overlap w (a • u) (b • v) = (star a * b) * overlap w u v := by
  rw [overlap, hermitian_scale, overlap, mul_left_comm]

/-- R113. Jednoczesna zmiana ramy spinorów i cechowania łączy zachowuje
całe zespolone nakładanie. -/
theorem overlap_gauge (U : Connection G) (g : V → Circle) (e : G.Adj x y)
    (u v : SeedPair) :
    overlap ((gauge U g).link e) ((g x : ℂ) • u) ((g y : ℂ) • v) =
      overlap (U.link e) u v := by
  rw [overlap_scale]
  simp only [overlap, gauge, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def,
    map_mul, Complex.conj_conj]
  have hx := Complex.conj_mul' (g x : ℂ)
  have hy := Complex.mul_conj' (g y : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_pow] at hx hy
  calc
    _ = ((starRingEnd ℂ (g x : ℂ)) * (g x : ℂ)) *
        ((g y : ℂ) * (starRingEnd ℂ (g y : ℂ))) *
        (starRingEnd ℂ (U.link e : ℂ) * hermitian u v) := by ring
    _ = _ := by rw [hx, hy, one_mul, one_mul]

/-! ### R113 · B34. Lokalna redukcja fazy do znaku -/

/-- R113 · B34. Wartość zespolona jest jednym z dwóch znaków. -/
def IsSign (z : ℂ) : Prop := z = 1 ∨ z = -1

theorem real_unit_iff_sign {z : ℂ} (hz : ‖z‖ = 1) : z.im = 0 ↔ IsSign z := by
  constructor
  · intro hi
    have hr : (z.re : ℂ) = z := by simpa [hi] using Complex.re_add_im z
    have ha : |z.re| = 1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, hr, hz]
    rw [← hr]
    rcases (abs_eq zero_le_one).mp ha with h | h
    · exact Or.inl (by rw [h, Complex.ofReal_one])
    · exact Or.inr (by rw [h, Complex.ofReal_neg, Complex.ofReal_one])
  · rintro (rfl | rfl) <;> simp

/-- R113 · B34. Gdy g jest rzeczywiste i niezerowe, zanik prądu po zmianie faz
jest równoważny temu, że ich iloraz to +1 albo −1. -/
theorem phase_ratio_iff {a b g : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hn : g ≠ 0) (hg : g.im = 0) :
    ((star a * b) * g).im = 0 ↔ IsSign (star a * b) := by
  have hr : g.re ≠ 0 := fun h => hn (Complex.ext h hg)
  have hab : ‖star a * b‖ = 1 := by simp [ha, hb]
  rw [← real_unit_iff_sign hab, Complex.mul_im, hg, mul_zero, zero_add]
  exact mul_eq_zero.trans (or_iff_left hr)

/-- R113 · B34. Przeniesienie znaku ze znanego końca, z kierunkiem odwrotnym. -/
theorem edge_sign_ratio {a b g : ℂ} (ha : IsSign a) (hb : ‖b‖ = 1)
    (hn : g ≠ 0) (hg : g.im = 0) :
    ((star a * b) * g).im = 0 ↔ IsSign b := by
  have h : ‖a‖ = 1 := by rcases ha with rfl | rfl <;> simp
  rw [phase_ratio_iff h hb hn hg]
  rcases ha with rfl | rfl
  · simp
  · simp [IsSign, neg_eq_iff_eq_neg, or_comm]

/-! ### R113 · B35. Od warunku lokalnego do wszystkich wierzchołków -/

/-- R113. Jawne dane ramy. Każdy spinor jest jednostkowy, a jego nakładania
po zadanym transporcie są rzeczywiste. Ich niezerowość jest osobnym warunkiem. -/
structure Frame (U : Connection G) (s : V → SeedPair) : Prop where
  unit : ∀ x, normSq (s x) = 1
  real : ∀ {x y : V} (e : G.Adj x y), (overlap (U.link e) (s x) (s y)).im = 0

def Live (U : Connection G) (s : V → SeedPair) : Prop :=
  ∀ {x y : V} (e : G.Adj x y), overlap (U.link e) (s x) (s y) ≠ 0

/-- R113. Jedynie warunek zaniku na każdej krawędzi. Współczynniki κ i q
są jawne, a normalizacja prądu przez stałą niezerową nie gra tu roli. -/
def ZeroCurrent (κ q : ℝ) (U : Connection G) (v : V → SeedPair) : Prop :=
  ∀ {x y : V} (e : G.Adj x y), (κ * q) * (overlap (U.link e) (v x) (v y)).im = 0

/-- R113. Przygotowanie przy tym samym transporcie i przy spinorze
przypiętym w r. Kierunki są zapisywane jako pary (X,C). -/
structure Prepared (r : V) (κ q : ℝ) (U : Connection G)
    (s v : V → SeedPair) : Prop where
  unit : ∀ x, normSq (v x) = 1
  rays : ∀ x, ray (s x) = ray (v x)
  pinned : v r = s r
  current : ZeroCurrent κ q U v

variable {κ q : ℝ} {U : Connection G} {s v : V → SeedPair} {r : V}

/-- R113 · B35. Gdy oba współczynniki są niezerowe, warunek rzeczywistości ramy
jest równoważny zanikowi jej własnego prądu na wszystkich łączach. -/
theorem frame_iff_zeroCurrent (hk : κ ≠ 0) (hq : q ≠ 0) :
    Frame U s ↔ (∀ x, normSq (s x) = 1) ∧ ZeroCurrent κ q U s := by
  constructor
  · intro hs
    refine ⟨hs.unit, ?_⟩
    intro x y e
    rw [hs.real e, mul_zero]
  · rintro ⟨hu, hj⟩
    refine ⟨hu, ?_⟩
    intro x y e
    exact (mul_eq_zero.mp (hj e)).resolve_left (mul_ne_zero hk hq)

theorem frame_live_iff (hs : Frame U s) :
    Live U s ↔ ∀ {x y : V}, G.Adj x y → chordSq (s x) (s y) < 4 :=
  ⟨fun h _ _ e => (edge_live_iff (U.link e) _ _ (hs.unit _) (hs.unit _)).mp (h e),
   fun h _ _ e => (edge_live_iff (U.link e) _ _ (hs.unit _) (hs.unit _)).mpr (h e)⟩

/-- R113 · B34. Ilorazy wzdłuż kolejnych krawędzi mnożą się,
bo pośrednia faza ma moduł jeden. -/
theorem sign_ratio_trans {a b c : ℂ} (hb : ‖b‖ = 1)
    (hab : IsSign (star a * b)) (hbc : IsSign (star b * c)) : IsSign (star a * c) := by
  have hh : b * star b = 1 := by rw [Complex.star_def, Complex.mul_conj', hb]; simp
  have eq : star a * c = (star a * b) * (star b * c) := by
    rw [mul_assoc, ← mul_assoc b, hh, one_mul]
  rw [eq]
  rcases hab with h | h <;> rcases hbc with k | k <;> rw [h, k] <;> simp [IsSign]

/-- R113 · B35. Bez przypięcia początku dowolne dwie fazy różnią się znakiem.
Dowód przechodzi po rzeczywistym spacerze łączącym wybrane wierzchołki. -/
theorem relative_signs_iff (hc : G.Connected) (hs : Frame U s) (hl : Live U s)
    (hk : κ ≠ 0) (hq : q ≠ 0) {a : V → ℂ} (ha : ∀ x, ‖a x‖ = 1) :
    ZeroCurrent κ q U (fun x => a x • s x) ↔
      ∀ x y, IsSign (star (a x) * a y) := by
  have step {x y : V} (e : G.Adj x y) :
      (κ * q) * (overlap (U.link e) (a x • s x) (a y • s y)).im = 0 ↔
        IsSign (star (a x) * a y) := by
    rw [overlap_scale, mul_eq_zero, or_iff_right (mul_ne_zero hk hq)]
    exact phase_ratio_iff (ha x) (ha y) (hl e) (hs.real e)
  constructor
  · intro h x y
    obtain ⟨p⟩ := hc x y
    induction p with
    | nil =>
      left
      rw [Complex.star_def, Complex.conj_mul', ha]
      simp
    | @cons x y z e p ih =>
      exact sign_ratio_trans (ha y) ((step e).mp (h e)) ih
  · exact fun h _ _ e => (step e).mpr (h _ _)

/-- R113 · B35. Czynnik odczytany ze spinora i ramy, przed redukcją do znaków. -/
def factorAt (s v : V → SeedPair) (x : V) : ℂ := hermitian (s x) (v x)

theorem factorAt_phase (hs : Frame U s) (h : Prepared r κ q U s v) (x : V) :
    ‖factorAt s v x‖ = 1 ∧ v x = factorAt s v x • s x :=
  (same_ray_phase _ _ (hs.unit x)).mp (h.rays x)

theorem factorAt_root (hs : Frame U s) (h : Prepared r κ q U s v) :
    factorAt s v r = 1 := by
  rw [factorAt, h.pinned, hermitian_self, hs.unit, Complex.ofReal_one]

/-- R113 · B35. Przy ustalonym początku fazy względem ramy są już znakami.
Nie ma ograniczenia okresu ani warunku dodatniości X. -/
theorem all_signs (hc : G.Connected) (hs : Frame U s) (hl : Live U s)
    (hk : κ ≠ 0) (hq : q ≠ 0) (h : Prepared r κ q U s v) (x : V) :
    IsSign (factorAt s v x) := by
  have ha := factorAt_phase hs h
  have hj : ZeroCurrent κ q U (fun x => factorAt s v x • s x) := by
    rw [show (fun x => factorAt s v x • s x) = v from funext fun y => (ha y).2.symm]
    exact h.current
  have he := (relative_signs_iff hc hs hl hk hq (fun y => (ha y).1)).mp hj r x
  rwa [factorAt_root hs h, star_one, one_mul] at he

/-! ### R113 · B35–B36. Swobodne znaki i jednoznaczność odtworzenia -/

/-- R113. Bit false oznacza znak +1. -/
def bitSign (b : Bool) : ℂ := if b then -1 else 1

theorem bitSign_injective : Function.Injective bitSign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [bitSign] at h

theorem bitSign_norm (b : Bool) : ‖bitSign b‖ = 1 := by
  cases b <;> simp [bitSign]

/-- R113. Maska przypina dokładnie jeden bit w wybranym wierzchołku. -/
abbrev Pinned (r : V) := {p : V → Bool // p r = false}

def signedField (s : V → SeedPair) (p : V → Bool) (x : V) : SeedPair :=
  bitSign (p x) • s x

theorem signedField_injective (hu : ∀ x, normSq (s x) = 1) :
    Function.Injective (signedField s) := by
  intro p p' h
  funext x
  apply bitSign_injective
  have he := congrArg (hermitian (s x)) (congrFun h x)
  rwa [signedField, signedField, read_phase _ (hu x), read_phase _ (hu x)] at he

/-- R113 · B35. Każda maska zachowuje zerowy prąd. W tym kierunku nie potrzeba
spójności ani niezerowości nakładań, κ lub q. -/
theorem free_start (hs : Frame U s) (p : Pinned r) (κ q : ℝ) :
    Prepared r κ q U s (signedField s p.val) := by
  constructor
  · intro x
    simp only [signedField, normSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul,
      bitSign_norm, one_mul]
    exact hs.unit x
  · intro x
    exact (ray_iff_phase _ _).mpr ⟨bitSign (p.val x), bitSign_norm _, rfl⟩
  · simp [signedField, p.property, bitSign]
  · intro x y e
    rw [signedField, signedField, overlap_scale]
    cases p.val x <;> cases p.val y <;> simp [bitSign, hs.real e]

/-- R113 · B35. Każdy dopuszczalny stan pochodzi z dokładnie jednej maski. -/
theorem free_signs (hc : G.Connected) (hs : Frame U s) (hl : Live U s)
    (hk : κ ≠ 0) (hq : q ≠ 0) (h : Prepared r κ q U s v) :
    ∃! p : Pinned r, v = signedField s p.val := by
  have hb (x : V) : ∃ b, factorAt s v x = bitSign b := by
    rcases all_signs hc hs hl hk hq h x with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  choose p hp using hb
  have hr : p r = false := bitSign_injective ((hp r).symm.trans (factorAt_root hs h))
  have he : v = signedField s p := by
    funext x
    rw [signedField, ← hp, ← (factorAt_phase hs h x).2]
  exact ⟨⟨p, hr⟩, he, fun _ hg => Subtype.ext (signedField_injective hs.unit (hg.symm.trans he))⟩

/-- R113. Ścisła równoważność warunków przygotowania i opisu przez znaki. -/
theorem prepared_iff_signed (hc : G.Connected) (hs : Frame U s) (hl : Live U s)
    (hk : κ ≠ 0) (hq : q ≠ 0) :
    Prepared r κ q U s v ↔ ∃! p : Pinned r, v = signedField s p.val := by
  refine ⟨free_signs hc hs hl hk hq, ?_⟩
  rintro ⟨p, rfl, _⟩
  exact free_start hs p _ _

/-- R113 · B36. Mapa z masek do przygotowań zachowuje wszystkie przypięte dane. -/
def prepare (hs : Frame U s) (κ q : ℝ) (p : Pinned r) :
    {v : V → SeedPair // Prepared r κ q U s v} :=
  ⟨signedField s p.val, free_start hs p κ q⟩

/-- R113 · B36. Bijekcja między przypiętymi maskami a polami spinorów,
bez ilorazu przez dodatkowe symetrie. -/
theorem initial_bijection (r : V) (hc : G.Connected) (hs : Frame U s) (hl : Live U s)
    (hk : κ ≠ 0) (hq : q ≠ 0) :
    Function.Bijective (prepare (r := r) hs κ q) := by
  constructor
  · intro p p' h
    exact Subtype.ext (signedField_injective hs.unit (congrArg Subtype.val h))
  · rintro ⟨v, h⟩
    obtain ⟨p, hp, _⟩ := free_signs hc hs hl hk hq h
    exact ⟨p, Subtype.ext hp.symm⟩

/-- R113. Po usunięciu początku każdy pozostały bit można nadać niezależnie. -/
def freeBits (r : V) : Pinned r ≃ ({x : V // x ≠ r} → Bool) := by
  classical
  exact {
    toFun := fun p x => p.val x.val
    invFun := fun f => ⟨fun x => if h : x = r then false else f ⟨x, h⟩, by simp⟩
    left_inv := by
      intro p
      apply Subtype.ext
      funext x
      by_cases h : x = r
      · subst x
        simp [p.property]
      · simp [h]
    right_inv := by
      intro f
      funext x
      simp [x.property] }

theorem pinned_count [Finite V] (r : V) :
    Nat.card (Pinned r) = 2 ^ (Nat.card V - 1) := by
  have hn : Nat.card {x : V // x ≠ r} = Nat.card V - 1 := by
    classical
    let _ := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = r)]
    simp
  rw [Nat.card_congr (freeBits r), Nat.card_fun, hn, Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- R113 · B36. Bijekcja przenosi liczbę przypiętych masek na zbiór pól
spełniających warunki początkowe. -/
theorem prepared_count [Finite V] (r : V) (hc : G.Connected) (hs : Frame U s) (hl : Live U s)
    (hk : κ ≠ 0) (hq : q ≠ 0) :
    Nat.card {v : V → SeedPair // Prepared r κ q U s v} = 2 ^ (Nat.card V - 1) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (initial_bijection r hc hs hl hk hq)),
    pinned_count]

/-- R113. Przy pełnym zbiorze 240 miejsc i bez warunku parzystości przypięty
początek pozostawia dokładnie 239 swobodnych znaków. -/
theorem prepared_count_240 [Finite V] (n : Nat.card V = 240) (r : V)
    (hc : G.Connected) (hs : Frame U s) (hl : Live U s) (hk : κ ≠ 0) (hq : q ≠ 0) :
    Nat.card {v : V → SeedPair // Prepared r κ q U s v} = 2 ^ 239 := by
  rw [prepared_count r hc hs hl hk hq, n]

/-! ### R113 · B36. Osobne ograniczenie do klas miejsc -/

variable {D : Type*} {π : V → D}

/-- R113 · B36. Stałość przypisanego spinora na włóknach danej etykiety.
To dodatkowe ograniczenie, którego nie ma w warunku Prepared. -/
def ConstantOnClasses (π : V → D) (v : V → SeedPair) : Prop :=
  ∀ x y, π x = π y → v x = v y

/-- R113 · B36. Maska na klasach daje pole stałe w obrębie każdej klasy,
o ile tę samą stałość ma rama odniesienia. -/
def prepareClasses (hs : Frame U s) (hc : ConstantOnClasses π s) (κ q : ℝ)
    (m : Pinned (π r)) :
    {v : V → SeedPair // Prepared r κ q U s v ∧ ConstantOnClasses π v} :=
  ⟨signedField s (m.val ∘ π), free_start hs ⟨m.val ∘ π, m.property⟩ κ q, by
    intro x y e
    simp only [signedField, Function.comp_apply, hc x y e, e]⟩

/-- R113 · B36. Jeśli wszystkie klasy występują, znaki na klasach odpowiadają
bijektywnie przygotowaniom stałym w obrębie klas. Surjektywność etykiety
wyklucza zliczanie bitów na pustych klasach. -/
theorem class_bijection (r : V) (hg : G.Connected) (hs : Frame U s) (hl : Live U s)
    (hk : κ ≠ 0) (hq : q ≠ 0) (hc : ConstantOnClasses π s) (hp : Function.Surjective π) :
    Function.Bijective (prepareClasses (r := r) hs hc κ q) := by
  constructor
  · intro m n h
    have e : m.val ∘ π = n.val ∘ π :=
      signedField_injective hs.unit (congrArg Subtype.val h)
    exact Subtype.ext (hp.injective_comp_right e)
  · rintro ⟨v, hv, hu⟩
    obtain ⟨p, he, _⟩ := free_signs hg hs hl hk hq hv
    have hm (x y : V) (e : π x = π y) : p.val x = p.val y := by
      have hw := hu x y e
      rw [he, signedField, signedField, hc x y e] at hw
      have ha := congrArg (hermitian (s y)) hw
      rw [read_phase _ (hs.unit y), read_phase _ (hs.unit y)] at ha
      exact bitSign_injective ha
    choose f hf using hp
    have hcomp (x : V) : p.val (f (π x)) = p.val x := hm _ _ (hf _)
    let m : Pinned (π r) := ⟨p.val ∘ f, (hcomp r).trans p.property⟩
    refine ⟨m, Subtype.ext ?_⟩
    change signedField s (m.val ∘ π) = v
    rw [he, show m.val ∘ π = p.val from funext hcomp]

/-- R113 · B36. Przy dodatkowym ograniczeniu wykładnik jest liczbą klas
pomniejszoną o jeden, niezależnie od liczby miejsc w klasie. -/
theorem class_count [Finite D] (r : V) (hg : G.Connected) (hs : Frame U s) (hl : Live U s)
    (hk : κ ≠ 0) (hq : q ≠ 0) (hc : ConstantOnClasses π s) (hp : Function.Surjective π) :
    Nat.card {v : V → SeedPair // Prepared r κ q U s v ∧ ConstantOnClasses π v} =
      2 ^ (Nat.card D - 1) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (class_bijection r hg hs hl hk hq hc hp)),
    pinned_count]

/-! ### R113 · Zastosowanie do 6 × 4 × 10 -/

/-- R113. Sąsiedztwo z trzech dodatnich kroków pamięci i ich odwrotności. -/
def forward (p q : Box240) : Prop := stepX p = q ∨ stepY p = q ∨ stepZ p = q

def boxGraph : SimpleGraph Box240 := SimpleGraph.fromRel forward

theorem box_forward_adj (p q : Box240) (h : forward p q) : boxGraph.Adj p q := by
  refine ⟨?_, Or.inl h⟩
  rcases h with rfl | rfl | rfl <;>
    simp only [stepX, stepY, stepZ, ne_eq, Prod.ext_iff, Fin.ext_iff] <;> omega

/-- R113. Z początku docieramy do każdego miejsca po trzech odcinkach
w kolejności X, Y, Z, z uwzględnieniem definicji kroków modulo długość osi. -/
theorem box_connected : boxGraph.Connected := by
  let site (i j k : ℕ) : Box240 :=
    (⟨i % 6, by omega⟩, ⟨j % 4, by omega⟩, ⟨k % 10, by omega⟩)
  have line (f : ℕ → Box240) (hf : ∀ i, forward (f i) (f (i + 1))) (n : ℕ) :
      boxGraph.Reachable (f 0) (f n) := by
    induction n with
    | zero => exact .rfl
    | succ n ih => exact ih.trans (box_forward_adj _ _ (hf n)).reachable
  apply (connected_iff_exists_forall_reachable boxGraph).mpr
  refine ⟨site 0 0 0, ?_⟩
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
  have hx := line (fun a => site a 0 0)
    (fun _ => Or.inl (by simp [site, stepX, Nat.mod_add_mod])) i
  have hy := line (fun b => site i b 0)
    (fun _ => Or.inr (Or.inl (by simp [site, stepY, Nat.mod_add_mod]))) j
  have hz := line (fun c => site i j c)
    (fun _ => Or.inr (Or.inr (by simp [site, stepZ, Nat.mod_add_mod]))) k
  simpa only [site, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]
    using (hx.trans hy).trans hz

/-- R113. Czwarta część obrotu jako łącze jednostkowe. -/
def quarter : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

/-- R113. Wartości tej funkcji będą użyte wyłącznie na sąsiednich miejscach. -/
def boxLink (p q : Box240) : Circle :=
  if p.1 = q.1 then
    if (p.2.1.val + 1) % 4 = q.2.1.val ∨ (p.2.2.val + 1) % 10 = q.2.2.val
    then quarter else quarter⁻¹
  else 1

theorem boxLink_steps (p : Box240) :
    boxLink p (stepX p) = 1 ∧ boxLink (stepX p) p = 1 ∧
    boxLink p (stepY p) = quarter ∧ boxLink (stepY p) p = quarter⁻¹ ∧
    boxLink p (stepZ p) = quarter ∧ boxLink (stepZ p) p = quarter⁻¹ := by
  have hx : p.1.val ≠ (p.1.val + 1) % 6 := by omega
  have hy : (p.2.1.val + 1) % 4 ≠ p.2.1.val := by omega
  have hz : (p.2.2.val + 1) % 10 ≠ p.2.2.val := by omega
  have hy' : (p.2.1.val + 1 + 1) % 4 ≠ p.2.1.val := by omega
  have hz' : (p.2.2.val + 1 + 1) % 10 ≠ p.2.2.val := by omega
  simp [boxLink, stepX, stepY, stepZ, Fin.ext_iff, hx, hx.symm, hy, hz, hy', hz']

theorem boxLink_reverse (p q : Box240) (h : forward p q) :
    boxLink q p = (boxLink p q)⁻¹ := by
  obtain ⟨a, a', b, b', c, c'⟩ := boxLink_steps p
  rcases h with rfl | rfl | rfl
  · rw [a, a', inv_one]
  · rw [b, b']
  · rw [c, c']

/-- R113. W dodatnich kierunkach X, Y, Z transport wynosi odpowiednio 1, i, i. -/
def boxTransport : Connection boxGraph where
  link {p q} _ := boxLink p q
  reverse := by
    intro p q e
    rcases e.2 with h | h
    · exact boxLink_reverse p q h
    · rw [boxLink_reverse q p h, inv_inv]

/-- R113. Specjalizacja dla pełnej siatki, bez utożsamiania miejsc o jednakowych
parzystościach współrzędnych. Ramę można sprawdzić przez rzeczywistość nakładań
oraz kryterium cięciwy z B33. -/
theorem box_prepared_count (r : Box240) {s : Box240 → SeedPair}
    (hs : Frame boxTransport s) (hl : Live boxTransport s) (hk : κ ≠ 0) (hq : q ≠ 0) :
    Nat.card {v : Box240 → SeedPair // Prepared r κ q boxTransport s v} = 2 ^ 239 := by
  have n : Nat.card Box240 = 240 := by rw [Nat.card_eq_fintype_card, card_box240]
  exact prepared_count_240 n r box_connected hs hl hk hq

/-! ### R113 · Jawna rama na całej siatce z czterech kierunków -/

/-- R113. Dla tej rodziny wystarczą jednostkowość, warunek 3X² = 1
i rzeczywiste C. Żaden wybór znaku X ani C nie jest potrzebny do zliczenia. -/
structure Reference (u : SeedPair) : Prop where
  unit : normSq u = 1
  latitude : 3 * blochX u ^ 2 = 1
  real : (blochC u).im = 0

/-- R113. Drugi obrót ramy zapisany na parze amplitud. -/
def transverse (u : SeedPair) : SeedPair :=
  let t : ℂ := ↑(Real.sqrt (1 / 2))
  (t * (Complex.I * u.1 + u.2), t * (-u.1 - Complex.I * u.2))

theorem transverse_profile (u : SeedPair) :
    normSq (transverse u) = normSq u ∧
    blochX (transverse u) = -blochX u ∧
    blochC (transverse u) = Complex.I * star (blochC u) := by
  have ht : 2 * Real.sqrt (1 / 2) ^ 2 = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, Complex.ext ?_ ?_⟩
  all_goals
    simp only [transverse, normSq, blochX, blochC, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  · linear_combination (u.1.re^2 + u.1.im^2 + u.2.re^2 + u.2.im^2) * ht
  · linear_combination -2 * (u.1.re * u.2.re + u.1.im * u.2.im) * ht
  · linear_combination 2 * (u.1.re * u.2.im - u.1.im * u.2.re) * ht
  · linear_combination (u.1.re^2 + u.1.im^2 - u.2.re^2 - u.2.im^2) * ht

theorem swap_profile (u : SeedPair) :
    normSq u.swap = normSq u ∧ blochX u.swap = blochX u ∧ blochC u.swap = -blochC u ∧
    hermitian u u.swap = (blochX u : ℂ) := by
  refine ⟨add_comm _ _, ?_, ?_, ?_⟩
  · simp only [blochX, Prod.fst_swap, Prod.snd_swap, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  · simp only [blochC, Prod.fst_swap, Prod.snd_swap, star_sub]
    ring
  · apply Complex.ext <;>
      simp only [hermitian, blochX, Prod.fst_swap, Prod.snd_swap, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

theorem transverse_gram {u : SeedPair} (h : (blochC u).im = 0) :
    hermitian u (transverse u) = Complex.I * (↑(Real.sqrt (1 / 2) * (blochC u).re) : ℂ) ∧
    hermitian u (transverse u).swap = -(↑(Real.sqrt (1 / 2) * (blochC u).re) : ℂ) := by
  simp only [blochC, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at h
  constructor <;> apply Complex.ext <;>
    simp only [hermitian, transverse, blochC, Prod.fst_swap, Prod.snd_swap, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · ring
  · linear_combination Real.sqrt (1 / 2) * h
  · linear_combination Real.sqrt (1 / 2) * h
  · ring

/-- R113. Cztery pary odpowiadające bitom L2. Pierwszy bit neguje C, drugi
zmienia znak X i mnoży C przez i. -/
def vertex (u : SeedPair) (b : HistoryBits) : SeedPair :=
  let w := if b.2 then transverse u else u
  if b.1 then w.swap else w

theorem vertex_profile {u : SeedPair} (h : Reference u) (b : HistoryBits) :
    normSq (vertex u b) = 1 ∧
    blochX (vertex u b) = (if b.2 then -blochX u else blochX u) ∧
    blochC (vertex u b) = bitSign b.1 * (if b.2 then Complex.I else 1) * blochC u := by
  have hc : star (blochC u) = blochC u := by
    apply Complex.ext <;> simp [h.real]
  obtain ⟨n, x, c⟩ := transverse_profile u
  obtain ⟨ns, xs, cs, _⟩ := swap_profile u
  obtain ⟨nt, xt, ct, _⟩ := swap_profile (transverse u)
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [vertex, bitSign, ns, xs, cs, nt, xt, ct, n, x, c, hc, h.unit]

theorem hermitian_reverse (u v : SeedPair) :
    hermitian v u = star (hermitian u v) := by
  simp only [hermitian, star_add, star_mul, star_star]

theorem hermitian_swap (u v : SeedPair) :
    hermitian u.swap v.swap = hermitian u v := add_comm _ _

/-- R113. Wartości przed dołączeniem fazy trzeciej osi i transportu. -/
theorem vertex_gram {u : SeedPair} (h : Reference u) (b : HistoryBits) :
    hermitian (vertex u b) (vertex u (flipA b)) = bitSign b.2 * (blochX u : ℂ) ∧
    hermitian (vertex u b) (vertex u (flipB b)) =
      bitSign b.2 * Complex.I * (↑(Real.sqrt (1 / 2) * (blochC u).re) : ℂ) ∧
    hermitian (vertex u b) (vertex u (flipAB b)) =
      -(↑(Real.sqrt (1 / 2) * (blochC u).re) : ℂ) := by
  let d : ℂ := ↑(Real.sqrt (1 / 2) * (blochC u).re)
  have a := (swap_profile u).2.2.2
  have a' : hermitian u.swap u = (blochX u : ℂ) := by
    rw [hermitian_reverse, a]; simp
  have at' : hermitian (transverse u) (transverse u).swap = -(blochX u : ℂ) := by
    rw [(swap_profile (transverse u)).2.2.2, (transverse_profile u).2.1, Complex.ofReal_neg]
  have at'' : hermitian (transverse u).swap (transverse u) = -(blochX u : ℂ) := by
    rw [hermitian_reverse, at']; simp
  obtain ⟨c, e⟩ := transverse_gram h.real
  have c' : hermitian (transverse u) u = -Complex.I * d := by
    rw [hermitian_reverse, c]; simp [d]
  have e' : hermitian (transverse u).swap u = -d := by
    rw [hermitian_reverse, e]; simp [d]
  have f : hermitian u.swap (transverse u) = -d := by
    simpa only [Prod.swap_swap] using (hermitian_swap u (transverse u).swap).trans e
  have f' : hermitian (transverse u) u.swap = -d := by
    rw [hermitian_reverse, f]; simp [d]
  rcases b with ⟨p,q⟩
  cases p <;> cases q <;>
    simp [vertex, flipA, flipB, flipAB, bitSign, hermitian_swap, a, a', at', at'', c, c',
      e, e', f, f', d]

/-- R113. Faza na co drugiej płaszczyźnie uwzględnia transport przez i wzdłuż osi Z. -/
def lastPhase (p : Box240) : ℂ := if p.2.2.val % 2 = 1 then Complex.I else 1

/-- R113. Rama odniesienia na wszystkich miejscach rzeczywistej karty L2. -/
def lifted (u : SeedPair) (p : Box240) : SeedPair :=
  lastPhase p • vertex u (locate240 p).1

theorem lastPhase_norm (p : Box240) : ‖lastPhase p‖ = 1 := by
  unfold lastPhase
  split <;> simp

theorem lastPhase_step (p : Box240) :
    star (lastPhase p) * lastPhase (stepZ p) =
      (if p.2.2.val % 2 = 1 then -Complex.I else Complex.I) := by
  by_cases h : p.2.2.val % 2 = 1
  · have hh : (p.2.2.val + 1) % 2 ≠ 1 := by omega
    simp [lastPhase, stepZ, h, hh]
  · have hh : (p.2.2.val + 1) % 2 = 1 := by omega
    simp [lastPhase, stepZ, h, hh]

theorem lifted_profile {u : SeedPair} (h : Reference u) (p : Box240) :
    normSq (lifted u p) = 1 ∧
    ray (lifted u p) = ray (vertex u (locate240 p).1) := by
  constructor
  · simp only [lifted, normSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul,
      lastPhase_norm, one_mul]
    exact (vertex_profile h _).1
  · exact ((ray_iff_phase _ _).mpr ⟨lastPhase p, lastPhase_norm p, rfl⟩).symm

/-- R113. Dokładne nakładania dla trzech dodatnich kroków. Współczynniki
zostały obliczone z reprezentantów, przed nadaniem swobodnych znaków. -/
theorem lifted_overlap {u : SeedPair} (h : Reference u) (p : Box240) :
    overlap (boxLink p (stepX p)) (lifted u p) (lifted u (stepX p)) =
      bitSign (locate240 p).1.2 * (blochX u : ℂ) ∧
    overlap (boxLink p (stepY p)) (lifted u p) (lifted u (stepY p)) =
      bitSign (locate240 p).1.2 * (↑(Real.sqrt (1 / 2) * (blochC u).re) : ℂ) ∧
    overlap (boxLink p (stepZ p)) (lifted u p) (lifted u (stepZ p)) =
      (if p.2.2.val % 2 = 1 then 1 else -1) *
        (↑(Real.sqrt (1 / 2) * (blochC u).re) : ℂ) := by
  obtain ⟨lx, _, ly, _, lz, _⟩ := boxLink_steps p
  obtain ⟨px, py, pz⟩ := locate240_equivariant p
  obtain ⟨a, b, c⟩ := vertex_gram h (locate240 p).1
  have hp : star (lastPhase p) * lastPhase p = 1 := by
    rw [Complex.star_def, Complex.conj_mul', lastPhase_norm]
    simp
  have hq : star (quarter : ℂ) = -Complex.I := Complex.conj_I
  have ax : lastPhase (stepX p) = lastPhase p := rfl
  have ay : lastPhase (stepY p) = lastPhase p := rfl
  simp only [lx, ly, lz, lifted, hermitian_scale, px, py, pz, eastPlace, northPlace, upPlace,
    overlap, ax, ay, hp, lastPhase_step, a, b, c, Circle.coe_one, star_one, hq, one_mul, true_and]
  constructor
  · linear_combination -(bitSign (locate240 p).1.2 *
      (↑(Real.sqrt (1 / 2) * (blochC u).re) : ℂ)) * Complex.I_sq
  · split
    · linear_combination -(↑(Real.sqrt (1 / 2) * (blochC u).re) : ℂ) * Complex.I_sq
    · linear_combination (↑(Real.sqrt (1 / 2) * (blochC u).re) : ℂ) * Complex.I_sq

theorem reference_amplitudes {u : SeedPair} (h : Reference u) :
    blochX u ≠ 0 ∧ Real.sqrt (1 / 2) * (blochC u).re ≠ 0 ∧
    (Real.sqrt (1 / 2) * (blochC u).re)^2 = blochX u ^ 2 := by
  have hx : blochX u ≠ 0 := by
    intro he
    have := h.latitude
    rw [he] at this
    norm_num at this
  have hc := bloch_radius_identity u
  rw [h.unit, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h.real] at hc
  have a : (Real.sqrt (1 / 2) * (blochC u).re)^2 = blochX u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [h.latitude]
  refine ⟨hx, ?_, a⟩
  intro he
  rw [he, zero_pow (by decide : 2 ≠ 0)] at a
  exact hx (sq_eq_zero_iff.mp a.symm)

theorem overlap_reverse (w : Circle) (u v : SeedPair) :
    overlap w⁻¹ v u = star (overlap w u v) := by
  rw [overlap, overlap, hermitian_reverse, star_mul, star_star, mul_comm, Circle.coe_inv_eq_conj,
    Complex.star_def, Complex.conj_conj]

/-- R113. Dla q ≠ 0 wartości łączy wynikają również z kątów qA przy
A = (0, π/(2q), π/(2q)). Używamy kanonicznej funkcji rot z L0. -/
theorem box_angles (hq : q ≠ 0) (p : Box240) :
    (boxLink p (stepX p) : ℂ) = rot (q * 0) ∧
    (boxLink p (stepY p) : ℂ) = rot (q * (Real.pi / (2 * q))) ∧
    (boxLink p (stepZ p) : ℂ) = rot (q * (Real.pi / (2 * q))) := by
  obtain ⟨a, _, b, _, c, _⟩ := boxLink_steps p
  have he : q * (Real.pi / (2 * q)) = Real.pi / 2 := by field_simp
  simp [a, b, c, he, rot, quarter]

/-- R113. Ograniczenie do trzech dodatnich osi daje ten sam test zaniku
co wszystkie skierowane krawędzie. Na osiach Y i Z sprzężone łącze −i
zamienia część urojoną po transporcie w przeciwną część rzeczywistą. -/
theorem box_current_iff (κ q : ℝ) (v : Box240 → SeedPair) :
    ZeroCurrent κ q boxTransport v ↔ ∀ p : Box240,
      κ * q * (hermitian (v p) (v (stepX p))).im = 0 ∧
      κ * q * (hermitian (v p) (v (stepY p))).re = 0 ∧
      κ * q * (hermitian (v p) (v (stepZ p))).re = 0 := by
  have eq (p : Box240) :
      (∀ y : Box240, forward p y → κ * q * (overlap (boxLink p y) (v p) (v y)).im = 0) ↔
      (κ * q * (hermitian (v p) (v (stepX p))).im = 0 ∧
       κ * q * (hermitian (v p) (v (stepY p))).re = 0 ∧
       κ * q * (hermitian (v p) (v (stepZ p))).re = 0) := by
    obtain ⟨a, _, b, _, c, _⟩ := boxLink_steps p
    have h₁ (u w : SeedPair) : overlap 1 u w = hermitian u w := by simp [overlap]
    have h₂ (u w : SeedPair) : (overlap quarter u w).im = -(hermitian u w).re := by
      simp [overlap, quarter]
    constructor
    · intro h
      have hx := h _ (Or.inl rfl)
      have hy := h _ (Or.inr (Or.inl rfl))
      have hz := h _ (Or.inr (Or.inr rfl))
      simpa only [a, b, c, h₁, h₂, mul_neg, neg_eq_zero] using And.intro hx (And.intro hy hz)
    · rintro ⟨hx, hy, hz⟩ y (rfl | rfl | rfl)
      · rw [a, h₁, hx]
      · rw [b, h₂, mul_neg, hy, neg_zero]
      · rw [c, h₂, mul_neg, hz, neg_zero]
  constructor
  · exact fun h p => (eq p).mp fun y f => h (box_forward_adj p y f)
  · intro h x y e
    change κ * q * (overlap (boxLink x y) (v x) (v y)).im = 0
    rcases e.2 with he | he
    · exact (eq x).mpr (h x) y he
    · rw [boxLink_reverse y x he, overlap_reverse, Complex.star_def, Complex.conj_im,
        mul_neg, (eq y).mpr (h y) x he, neg_zero]

/-- R113. Wszystkie nakładania ramy są rzeczywiste i niezerowe, również
przy przejściu przez brzegi okresowe. -/
theorem edge_live {u : SeedPair} (h : Reference u) (p q : Box240) (e : boxGraph.Adj p q) :
    (overlap (boxTransport.link e) (lifted u p) (lifted u q)).im = 0 ∧
    overlap (boxTransport.link e) (lifted u p) (lifted u q) ≠ 0 := by
  have aux (x y : Box240) (f : forward x y) :
      (overlap (boxLink x y) (lifted u x) (lifted u y)).im = 0 ∧
      overlap (boxLink x y) (lifted u x) (lifted u y) ≠ 0 := by
    obtain ⟨hx, hy, _⟩ := reference_amplitudes h
    have hc : (blochC u).re ≠ 0 := right_ne_zero_of_mul hy
    obtain ⟨a, b, c⟩ := lifted_overlap h x
    rcases f with rfl | rfl | rfl
    · rw [a]
      cases (locate240 x).1.2 <;> simp [bitSign, hx]
    · rw [b]
      cases (locate240 x).1.2 <;> simp [bitSign, hc]
    · rw [c]
      split <;> simp [hc]
  change (overlap (boxLink p q) _ _).im = 0 ∧ overlap (boxLink p q) _ _ ≠ 0
  rcases e.2 with he | he
  · exact aux p q he
  · obtain ⟨hr, hn⟩ := aux q p he
    rw [boxLink_reverse q p he, overlap_reverse]
    simp [hr, hn]

theorem lifted_frame {u : SeedPair} (h : Reference u) :
    Frame boxTransport (lifted u) ∧ Live boxTransport (lifted u) :=
  ⟨⟨fun p => (lifted_profile h p).1, fun {p q} e => (edge_live h p q e).1⟩,
   fun {p q} e => (edge_live h p q e).2⟩

/-- R113. Dla każdej takiej referencji założenia zliczenia są spełnione
na grafie okresowym. -/
theorem full_box_count {u : SeedPair} (h : Reference u) (hk : κ ≠ 0) (hq : q ≠ 0) :
    Nat.card {v : Box240 → SeedPair //
      Prepared (0, 0, 0) κ q boxTransport (lifted u) v} = 2 ^ 239 :=
  box_prepared_count _ (lifted_frame h).1 (lifted_frame h).2 hk hq

/-- R113. Dodatnia karta jest niepusta. Świadek ma obie amplitudy rzeczywiste. -/
theorem positive_example :
    ∃ u : SeedPair, Reference u ∧ 0 < blochX u ∧ 0 < (blochC u).re := by
  let c : ℝ := Real.sqrt (2 / 3)
  let a : ℝ := Real.sqrt ((1 + c) / 2)
  let b : ℝ := Real.sqrt ((1 - c) / 2)
  have hc : c^2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hcp : 0 < c := by unfold c; positivity
  have hc1 : c < 1 := by nlinarith
  have ha : a^2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
  have hb : b^2 = (1 - c) / 2 := Real.sq_sqrt (by linarith)
  have hap : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hbp : 0 < b := Real.sqrt_pos.mpr (by linarith)
  let u : SeedPair := (a, b)
  have hn : normSq u = 1 := by
    simp only [u, normSq, Complex.norm_real, Real.norm_eq_abs, sq_abs, ha, hb]
    ring
  have hx : blochX u = 2 * a * b := by
    simp [u, blochX, mul_assoc]
  have hxl : 3 * blochX u ^ 2 = 1 := by
    rw [hx, mul_pow, mul_pow, ha, hb]
    nlinarith
  have he : blochC u = c := by
    simp only [u, blochC, star_sub, Complex.star_def, Complex.conj_ofReal]
    norm_cast
    nlinarith
  refine ⟨u, ⟨hn, hxl, ?_⟩, ?_, ?_⟩
  · rw [he, Complex.ofReal_im]
  · rw [hx]
    positivity
  · rw [he, Complex.ofReal_re]
    exact hcp

/-- R113. Przypięcie początku siatki ustala dokładnie referencyjny spinor. -/
theorem lifted_origin (u : SeedPair) : lifted u (0, 0, 0) = u := by
  change (1 : ℂ) • u = u
  exact one_smul _ _

/-- R113. Warunki na odczyt, jednostkowość, początek i prąd są równoważne
istnieniu jednej i tylko jednej przypiętej maski. Nie zakładamy faz lokalnych. -/
theorem full_box_classification {u : SeedPair} (h : Reference u)
    (hk : κ ≠ 0) (hq : q ≠ 0) (v : Box240 → SeedPair) :
    ((∀ p, normSq (v p) = 1) ∧ (∀ p, ray (v p) = ray (vertex u (locate240 p).1)) ∧
      v (0, 0, 0) = u ∧ ZeroCurrent κ q boxTransport v) ↔
      ∃! m : Pinned ((0, 0, 0) : Box240), v = signedField (lifted u) m.val := by
  rw [← prepared_iff_signed box_connected (lifted_frame h).1 (lifted_frame h).2 hk hq]
  constructor
  · rintro ⟨hn, hr, hp, hj⟩
    exact ⟨hn, fun p => (lifted_profile h p).2.trans (hr p).symm,
      hp.trans (lifted_origin u).symm, hj⟩
  · intro hv
    exact ⟨hv.unit, fun p => (hv.rays p).symm.trans (lifted_profile h p).2,
      hv.pinned.trans (lifted_origin u), hv.current⟩

end SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase

end

/-!
## R114, R115, R117. Maski początkowe i znaki na torusie

Zliczenie R114–R115 zaczyna się po redukcji faz do znaków. Okres dzielący dwa
ogranicza maskę początkową. W R117 maska jest dowolna. Iloczyn na ścianie
dotyczy znaków nakładań po transporcie. Samo stałe połączenie ma obieg równy
jeden. Wszystkie wnioski są skończonymi tożsamościami i nierównościami,
bez założenia prawa ruchu, energii lub trwałości figury.
-/

noncomputable section

namespace SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs

open SeedCore.L2_Memory240

/-- R114, R117. Kierunki dodatnie X, Y, Z mają odpowiednio indeksy 0, 1, 2. -/
abbrev Axis := Fin 3

def step : Axis → Box240 → Box240
  | 0 => stepX
  | 1 => stepY
  | 2 => stepZ

def stepPerm : Axis → Equiv.Perm Box240
  | 0 => (Equiv.addRight 1).prodCongr (Equiv.refl _)
  | 1 => (Equiv.refl _).prodCongr ((Equiv.addRight 1).prodCongr (Equiv.refl _))
  | 2 => (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.addRight 1))

theorem perm_step (i : Axis) (x : Box240) : stepPerm i x = step i x := by
  fin_cases i <;> rfl

theorem step_comm (i j : Axis) (x : Box240) : step i (step j x) = step j (step i x) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- R114. Bit `false` oznacza znak +1, a `true` oznacza −1. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

abbrev Mask := Box240 → Bool

def origin : Box240 := (0, 0, 0)

def oddBit {n : ℕ} (a : Fin n) : Bool := decide (a.val % 2 = 1)

/-- R114. Trzy parzystości dają osiem klas. Dwie ostatnie etykietują
cztery wiersze równoległe do X w komórce o bokach 2, 2, 2. -/
def parity (x : Box240) : Bool × HistoryBits := (oddBit x.1, oddBit x.2.1, oddBit x.2.2)

def representative (a : Bool) (b : HistoryBits) : Box240 :=
  (if a then 1 else 0, if b.1 then 1 else 0, if b.2 then 1 else 0)

theorem parity_representative : ∀ a b, parity (representative a b) = (a, b) := by decide

def PeriodTwo (p : Mask) : Prop := ∀ x y, parity x = parity y → p x = p y

/-- R114. Zmiana parzystości zachodzi także przy przejściu przez szew torusa. -/
theorem parity_step (x : Box240) :
    parity (stepX x) = (!(parity x).1, (parity x).2) ∧
    parity (stepY x) = ((parity x).1, flipA (parity x).2) ∧
    parity (stepZ x) = ((parity x).1, flipB (parity x).2) := by
  have hx : ∀ i : Fin 6, oddBit (i + 1) = !oddBit i := by decide
  have hy : ∀ i : Fin 4, oddBit (i + 1) = !oddBit i := by decide
  have hz : ∀ i : Fin 10, oddBit (i + 1) = !oddBit i := by decide
  exact ⟨Prod.ext (hx x.1) rfl, Prod.ext rfl (Prod.ext (hy x.2.1) rfl),
    Prod.ext rfl (Prod.ext rfl (hz x.2.2))⟩

theorem two_step_reduce {n : ℕ} [NeZero n] (hn : 2 ≤ n) (f : Fin n → Bool)
    (h : ∀ i, f (i + 1 + 1) = f i) (i : Fin n) : f i = f (if oddBit i then 1 else 0) := by
  suffices ∀ k (hk : k < n), f ⟨k, hk⟩ = f (if decide (k % 2 = 1) then 1 else 0) from
    this i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => rfl
    | 1 =>
      have he : (⟨1, hk⟩ : Fin n) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])
      rw [he]
      rfl
    | k + 2 =>
      let j : Fin n := ⟨k, by omega⟩
      have he : (⟨k + 2, hk⟩ : Fin n) = j + 1 + 1 := by
        apply Fin.ext
        have h1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        simp only [Fin.val_add, h1, j, Nat.mod_eq_of_lt (by omega : k + 1 < n),
          Nat.mod_eq_of_lt hk]
      rw [he, h, show (k + 2) % 2 = k % 2 by omega]
      exact ih k (by omega) (by omega)

/-- R114. Stałość na klasach parzystości jest równoważna niezmienności
po dwóch przesunięciach na każdej osi. Dopuszczamy także maski stałe. -/
theorem period_two_iff (p : Mask) :
    PeriodTwo p ↔ ∀ i x, p (step i (step i x)) = p x := by
  constructor
  · intro hp i x
    apply hp
    fin_cases i
    · change parity (stepX (stepX x)) = _
      rw [(parity_step _).1, (parity_step x).1]
      simp
    · change parity (stepY (stepY x)) = _
      rw [(parity_step _).2.1, (parity_step x).2.1]
      simp [flipA]
    · change parity (stepZ (stepZ x)) = _
      rw [(parity_step _).2.2, (parity_step x).2.2]
      simp [flipB]
  · intro h
    have reduce (x : Box240) : p x = p (representative (parity x).1 (parity x).2) := by
      rcases x with ⟨a, b, c⟩
      let a' : Fin 6 := if oddBit a then 1 else 0
      let b' : Fin 4 := if oddBit b then 1 else 0
      exact (two_step_reduce (by decide : 2 ≤ 6) (fun u => p (u, b, c))
          (fun u => h 0 (u, b, c)) a).trans <|
        (two_step_reduce (by decide : 2 ≤ 4) (fun u => p (a', u, c))
          (fun u => h 1 (a', u, c)) b).trans <|
        two_step_reduce (by decide : 2 ≤ 10) (fun u => p (a', b', u))
          (fun u => h 2 (a', b', u)) c
    intro x y he
    rw [reduce x, reduce y, he]

/-- R114. Przypięte maski na wszystkich 240 miejscach z warunkiem okresu. -/
abbrev Choices := {p : Mask // p origin = false ∧ PeriodTwo p}

/-- R114. Trzy wolne znaki przy parzystym X oraz cztery iloczyny wzdłuż X. -/
abbrev Threads := Bool × Bool × Bool
abbrev Orientations := HistoryBits → Bool

def thread (t : Threads) : HistoryBits → Bool
  | (false, false) => false
  | (false, true) => t.1
  | (true, false) => t.2.1
  | (true, true) => t.2.2

def readThreads (p : Mask) : Threads :=
  (p (representative false (false, true)), p (representative false (true, false)),
    p (representative false (true, true)))

def drift (p : Mask) (b : HistoryBits) : Bool :=
  p (representative false b) ^^ p (representative true b)

def stitch (d : Orientations) (t : Threads) : Choices :=
  ⟨fun x => thread t (parity x).2 ^^ ((parity x).1 && d (parity x).2),
    rfl, by intro x y h; simp only [h]⟩

theorem stitch_at (d : Orientations) (t : Threads) (a : Bool) (b : HistoryBits) :
    (stitch d t).val (representative a b) = (thread t b ^^ (a && d b)) := by
  simp only [stitch, parity_representative]

theorem drift_stitch (d : Orientations) (t : Threads) : drift (stitch d t).val = d := by
  funext b
  simp [drift, stitch_at]

theorem thread_read (p : Choices) (b : HistoryBits) :
    thread (readThreads p.val) b = p.val (representative false b) := by
  rcases b with ⟨a, c⟩
  cases a <;> cases c
  · exact p.property.1.symm
  all_goals rfl

theorem stitch_read (p : Choices) : stitch (drift p.val) (readThreads p.val) = p := by
  apply Subtype.ext
  funext x
  have h (a : Bool) (b : HistoryBits) :
      (stitch (drift p.val) (readThreads p.val)).val (representative a b) =
      p.val (representative a b) := by
    rw [stitch_at, thread_read]
    cases a <;> simp [drift]
  let r := representative (parity x).1 (parity x).2
  have hr : parity r = parity x := parity_representative _ _
  exact ((stitch _ _).property.2 x r hr.symm).trans <| (h _ _).trans (p.property.2 r x hr)

/-- R114. Jednoznaczna parametryzacja przypiętych masek okresu dzielącego dwa.
Pierwsza składowa to cztery iloczyny, druga odtwarza pozostałe trzy znaki. -/
def initial_bijection : Choices ≃ Orientations × Threads where
  toFun p := (drift p.val, readThreads p.val)
  invFun x := stitch x.1 x.2
  left_inv := stitch_read
  right_inv := by
    rintro ⟨d, t⟩
    refine Prod.ext (drift_stitch d t) ?_
    change readThreads (stitch d t).val = t
    simp [readThreads, stitch_at, thread]

/-- R114. Na każdej dodatniej krawędzi X ten sam iloczyn odczytuje się
z parzystości poprzecznych, również dla nieparzystego początku krawędzi. -/
theorem orientation_read (p : Choices) (x : Box240) :
    sign (p.val x) * sign (p.val (stepX x)) = sign (drift p.val (parity x).2) := by
  rw [← sign_xor]
  have hx := (parity_step x).1
  have he (y : Box240) : p.val y = p.val (representative (parity y).1 (parity y).2) :=
    p.property.2 _ _ (parity_representative _ _).symm
  rw [he x, he (stepX x), hx]
  cases (parity x).1 <;> simp [drift, Bool.xor_comm]

/-- R114. Liczność dla dowolnego warunku na cztery iloczyny. -/
theorem orientation_count (P : Orientations → Prop) :
    Nat.card {p : Choices // P (drift p.val)} = Nat.card {d : Orientations // P d} * 8 := by
  let e : {p : Choices // P (drift p.val)} ≃ {d : Orientations // P d} × Threads :=
    { toFun := fun p => (⟨drift p.val.val, p.property⟩, readThreads p.val.val)
      invFun := fun q => ⟨stitch q.1.val q.2, by rw [drift_stitch]; exact q.1.property⟩
      left_inv := fun p => Subtype.ext (stitch_read p.val)
      right_inv := by
        rintro ⟨⟨d, hd⟩, t⟩
        refine Prod.ext (Subtype.ext (drift_stitch d t)) ?_
        change readThreads (stitch d t).val = t
        exact congrArg (fun x : Orientations × Threads => x.2)
          (initial_bijection.apply_symm_apply (d, t)) }
  rw [Nat.card_congr e, Nat.card_prod]
  simp [Threads, Nat.card_eq_fintype_card]

/-- R114. Każdy z 16 możliwych układów iloczynów ma dokładnie osiem realizacji. -/
theorem drift_count (d : Orientations) :
    Nat.card {p : Choices // drift p.val = d} = 8 := by
  rw [orientation_count (fun a => a = d), Nat.card_eq_fintype_card,
    Fintype.card_subtype_eq, one_mul]

/-- R114. Szesnaście układów po osiem masek daje 128 przygotowań znakowych. -/
theorem sign_counts :
    Fintype.card Threads = 8 ∧ Fintype.card Orientations = 16 ∧ Nat.card Choices = 128 := by
  rw [Nat.card_congr initial_bijection, Nat.card_eq_fintype_card]
  simp [Orientations, HistoryBits, Threads]

/-- R115. Suma czterech znaków oraz trzy rodzaje wzorów z dwoma znakami każdego rodzaju. -/
def degree (d : Orientations) : ℤ := ∑ b, sign (d b)

def checks (c : Bool) (b : HistoryBits) : Bool := c ^^ b.1 ^^ b.2

def strips (c : Bool) (b : HistoryBits) : Bool := c ^^ b.1

def stripes (c : Bool) (b : HistoryBits) : Bool := c ^^ b.2

def Checkerboard (d : Orientations) : Prop := d = checks false ∨ d = checks true

def Bands (d : Orientations) : Prop :=
  d = strips false ∨ d = strips true ∨ d = stripes false ∨ d = stripes true

/-- R115. Szachownica zmienia znak po każdym z dwóch przesunięć poprzecznych. -/
theorem checkerboard_iff : ∀ d : Orientations,
    Checkerboard d ↔ ∀ b, d (flipA b) = !d b ∧ d (flipB b) = !d b := by
  unfold Checkerboard
  decide

/-- R115. W pasach zmiana następuje w jednej osi poprzecznej,
a przesunięcie w drugiej pozostawia wszystkie znaki bez zmian. -/
theorem bands_iff : ∀ d : Orientations, Bands d ↔
    (∀ b, d (flipA b) = !d b ∧ d (flipB b) = d b) ∨
    (∀ b, d (flipA b) = d b ∧ d (flipB b) = !d b) := by
  unfold Bands
  decide

/-- R115. Sześć wzorów o zerowej sumie tworzy rozłączny podział. -/
theorem degree_zero : ∀ d : Orientations, degree d = 0 ↔ Checkerboard d ∨ Bands d := by
  unfold Checkerboard Bands
  decide

theorem checkerboard_not_bands : ∀ d : Orientations, Checkerboard d → ¬ Bands d := by
  unfold Checkerboard Bands
  decide

/-- R115. Spośród sześciu układów o sumie zero dwa to szachownice i cztery to pasy. -/
theorem pattern_counts :
    Nat.card {d : Orientations // degree d = 0} = 6 ∧
    Nat.card {d : Orientations // Checkerboard d} = 2 ∧
    Nat.card {d : Orientations // Bands d} = 4 := by
  unfold Checkerboard Bands
  simp only [Nat.card_eq_fintype_card]
  decide

/-- R115. Wśród przypiętych masek okresu dzielącego dwa mamy 48 o sumie zero,
z czego 16 to szachownice i 32 to pasy. Wniosek dotyczy samych znaków. -/
theorem zero_sum_split :
    Nat.card {p : Choices // degree (drift p.val) = 0} = 48 ∧
    Nat.card {p : Choices // Checkerboard (drift p.val)} = 16 ∧
    Nat.card {p : Choices // Bands (drift p.val)} = 32 := by
  rw [orientation_count (fun d => degree d = 0), orientation_count Checkerboard,
    orientation_count Bands, pattern_counts.1, pattern_counts.2.1, pattern_counts.2.2]
  decide

/-! ### R117. Ściany i podwójne zliczenie z dowolnymi rzeczywistymi wagami -/

/-- R117. Krawędź to oś i początek. Ściana to początek i pierwsza oś
jednej z trzech uporządkowanych par XY, YZ, ZX. -/
abbrev Edge := Axis × Box240
abbrev Face := Box240 × Axis
abbrev Weights := Edge → ℝ

def nextAxis (i : Axis) : Axis := i + 1

theorem next_ne : ∀ i, i ≠ nextAxis i := by decide

theorem axis_order : ∀ i j, i ≠ j → nextAxis i = j ∨ nextAxis j = i := by decide

theorem step_ne (i : Axis) (x : Box240) : step i x ≠ x := by
  intro h
  have he := congrArg parity h
  fin_cases i
  · change parity (stepX x) = _ at he
    rw [(parity_step x).1] at he
    simpa using congrArg Prod.fst he
  · change parity (stepY x) = _ at he
    rw [(parity_step x).2.1] at he
    simpa [flipA] using congrArg (fun b => b.2.1) he
  · change parity (stepZ x) = _ at he
    rw [(parity_step x).2.2] at he
    simpa [flipB] using congrArg (fun b => b.2.2) he

/-- R117. Torus ma 720 dodatnio zorientowanych krawędzi i 720 ścian. -/
theorem torus_counts : Fintype.card Edge = 720 ∧ Fintype.card Face = 720 := by
  rw [Fintype.card_prod, Fintype.card_prod Box240 Axis, card_box240]
  decide

/-- R117. Przeciwległe boki są zapisane w tej samej dodatniej orientacji.
Do iloczynu znaków ±1 odwrócenie orientacji niczego nie wnosi. -/
def boundary (a : Face) : Finset Edge :=
  let x := a.1
  let i := a.2
  let j := nextAxis i
  {(i, x), (j, x), (i, step j x), (j, step i x)}

theorem four_sides (a : Face) : (boundary a).card = 4 := by
  rcases a with ⟨x, i⟩
  simp [boundary, next_ne i, (next_ne i).symm, (step_ne _ x).symm]

def squareCost (w : Weights) (i j : Axis) (x : Box240) : ℝ :=
  w (i, x) + w (j, x) + w (i, step j x) + w (j, step i x)

def faceCost (w : Weights) (a : Face) : ℝ := squareCost w a.2 (nextAxis a.2) a.1

def mass (w : Weights) : ℝ := ∑ e, w e

def FaceFloor (w : Weights) : Prop := ∀ a, 1 ≤ faceCost w a

def Saturated (w : Weights) : Prop := ∀ a, faceCost w a = 1

theorem faceCost_boundary (w : Weights) (a : Face) :
    faceCost w a = ∑ e ∈ boundary a, w e := by
  rcases a with ⟨x, i⟩
  simp [boundary, faceCost, squareCost, next_ne i, (next_ne i).symm,
    (step_ne _ x).symm, add_assoc]

theorem saturated_square {w : Weights} (h : Saturated w) {i j : Axis} (hij : i ≠ j)
    (x : Box240) : squareCost w i j x = 1 := by
  rcases axis_order _ _ hij with he | he
  · subst j
    exact h (x, i)
  · subst i
    have hs : squareCost w j (nextAxis j) x = 1 := h (x, j)
    rw [← hs]
    unfold squareCost
    ring

theorem sum_step (g : Box240 → ℝ) (i : Axis) : (∑ x, g (step i x)) = ∑ x, g x := by
  simpa only [perm_step] using Equiv.sum_comp (stepPerm i) g

theorem square_sum (w : Weights) (i j : Axis) :
    (∑ x, squareCost w i j x) = 2 * ((∑ x, w (i, x)) + ∑ x, w (j, x)) := by
  simp only [squareCost, Finset.sum_add_distrib]
  rw [sum_step (fun x => w (i, x)) j, sum_step (fun x => w (j, x)) i]
  ring

/-- R117, B37. Podwójne zliczenie na torusie 6 × 4 × 10, również dla wag
ujemnych. Przesunięcie podstawy ściany jest permutacją indeksów. -/
theorem all_faces (w : Weights) : (∑ a, faceCost w a) = 4 * mass w := by
  rw [Fintype.sum_prod_type (faceCost w), mass, Fintype.sum_prod_type w]
  simp only [Fin.sum_univ_three, faceCost, Finset.sum_add_distrib, square_sum]
  change 2 * ((∑ x, w (0, x)) + ∑ x, w (1, x)) +
         2 * ((∑ x, w (1, x)) + ∑ x, w (2, x)) +
         2 * ((∑ x, w (2, x)) + ∑ x, w (0, x)) = _
  ring

/-- R117. Dla każdej konkretnej krawędzi są dokładnie cztery różne ściany
zawierające ją w swoim brzegu. Wystarczy użyć wagi punktowej. -/
theorem four_incident_faces (e : Edge) :
    (Finset.univ.filter fun a : Face => e ∈ boundary a).card = 4 := by
  let w : Weights := fun d => if e = d then 1 else 0
  have hw : mass w = 1 := by simp [mass, w]
  have ha (a : Face) : faceCost w a = if e ∈ boundary a then 1 else 0 := by
    rw [faceCost_boundary]
    exact Finset.sum_ite_eq _ _ (fun _ => 1)
  have he := all_faces w
  simp only [ha, Finset.sum_boole, hw, mul_one] at he
  exact_mod_cast he

/-- R117, B37. Dolne ograniczenie dla sumy wag wymaga jedynie kosztu
co najmniej jeden na każdej ścianie. -/
theorem fewest_edges (w : Weights) (h : FaceFloor w) : 180 ≤ mass w := by
  have he : (∑ _a : Face, (1 : ℝ)) ≤ ∑ a, faceCost w a :=
    Finset.sum_le_sum (fun a _ => h a)
  rw [all_faces] at he
  norm_num [torus_counts.2] at he
  linarith

/-- R117, B37. Przy lokalnym ograniczeniu równość zachodzi wtedy i tylko
wtedy, gdy każda z 720 ścian ma koszt dokładnie jeden. -/
theorem floor_iff (w : Weights) (h : FaceFloor w) : mass w = 180 ↔ Saturated w := by
  have he : (∑ _a : Face, (1 : ℝ)) = ∑ a, faceCost w a ↔
      ∀ a ∈ (Finset.univ : Finset Face), (1 : ℝ) = faceCost w a :=
    Finset.sum_eq_sum_iff_of_le (fun a _ => h a)
  rw [all_faces] at he
  have hc : (∑ _a : Face, (1 : ℝ)) = 720 := by norm_num [torus_counts.2]
  rw [hc] at he
  simp only [Finset.mem_univ, forall_const] at he
  constructor
  · intro hm a
    have hs := he.mp (by rw [hm]; norm_num)
    exact (hs a).symm
  · intro hs
    have ht := he.mpr (fun a => (hs a).symm)
    linarith

theorem saturated_mass (w : Weights) (h : Saturated w) : mass w = 180 :=
  (floor_iff w (fun a => (h a).ge)).mpr h

/-- R117. Nasycenie rozdziela masę po równo na trzy osie. Dla wag
binarnych każda z nich zawiera dokładnie 60 wybranych krawędzi. -/
theorem saturated_axis_mass {w : Weights} (h : Saturated w) (i : Axis) :
    (∑ x, w (i, x)) = 60 := by
  have pair (a b : Axis) (hab : a ≠ b) :
      2 * ((∑ x, w (a, x)) + ∑ x, w (b, x)) = 240 := by
    rw [← square_sum]
    simp only [saturated_square h hab, Finset.sum_const, Finset.card_univ, card_box240]
    norm_num
  have h₁ := pair i (nextAxis i) (next_ne _)
  have h₂ := pair (nextAxis i) (nextAxis (nextAxis i)) (next_ne _)
  have h₃ := pair i (nextAxis (nextAxis i))
    ((by decide : ∀ a, a ≠ nextAxis (nextAxis a)) i)
  linarith

/-! ### R117. Znaki na brzegu i niezmienność przy zmianie maski -/

/-- R117. Bit ujemności na dodatnio zorientowanej krawędzi. -/
abbrev EdgeSigns := Edge → Bool

def switched (s : EdgeSigns) (p : Mask) (e : Edge) : Bool :=
  s e ^^ (p e.2 ^^ p (step e.1 e.2))

def oddFace (s : EdgeSigns) (i j : Axis) (x : Box240) : Bool :=
  s (i, x) ^^ s (j, x) ^^ s (i, step j x) ^^ s (j, step i x)

def squareProduct (s : EdgeSigns) (i j : Axis) (x : Box240) : ℤ :=
  sign (s (i, x)) * sign (s (j, x)) *
    sign (s (i, step j x)) * sign (s (j, step i x))

def faceProduct (s : EdgeSigns) (a : Face) : ℤ :=
  squareProduct s a.2 (nextAxis a.2) a.1

def OddFaces (s : EdgeSigns) : Prop := ∀ a, faceProduct s a = -1

theorem squareProduct_eq (s : EdgeSigns) (i j : Axis) (x : Box240) :
    squareProduct s i j x = sign (oddFace s i j x) := by
  simp only [squareProduct, oddFace, sign_xor]

/-- R117, B40. Każdy z czterech znaków wierzchołkowych występuje dwa razy. -/
theorem mask_parity (s : EdgeSigns) (p : Mask) (i j : Axis) (x : Box240) :
    oddFace (switched s p) i j x = oddFace s i j x := by
  unfold oddFace switched
  dsimp only
  rw [step_comm i j x]
  have cancel (a b c d : Bool) :
      ((a ^^ b) ^^ (a ^^ c) ^^ (c ^^ d) ^^ (b ^^ d)) = false := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have pair : ∀ a b c d : Bool,
      ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  rw [pair (s (i, x)) _ (s (j, x)) _, pair _ _ (s (i, step j x)) _,
    pair _ _ (s (j, step i x)) _, cancel, Bool.xor_false]

theorem mask_product (s : EdgeSigns) (p : Mask) (i j : Axis) (x : Box240) :
    squareProduct (switched s p) i j x = squareProduct s i j x := by
  rw [squareProduct_eq, mask_parity, squareProduct_eq]

/-- R117. Ustalona rama znaków na klasach parzystości.
Wzdłuż X znak jest dodatni. Bity ujemności Y i Z to odpowiednio
x + y i x + y + z modulo dwa. -/
def bareBit (i : Axis) (r : Bool × HistoryBits) : Bool :=
  match i with
  | 0 => false
  | 1 => r.1 ^^ r.2.1
  | 2 => r.1 ^^ r.2.1 ^^ r.2.2

def bare (e : Edge) : Bool := bareBit e.1 (parity e.2)

def maskEdge (p : Mask) : EdgeSigns := switched bare p

/-- R117. Zmiana maski z p na q jest przełączeniem w miejscach,
w których bity masek się różnią. -/
theorem change_mask (p q : Mask) :
    switched (maskEdge p) (fun x => p x ^^ q x) = maskEdge q := by
  funext e
  have he : ∀ s a b c d : Bool,
      ((s ^^ (a ^^ b)) ^^ ((a ^^ c) ^^ (b ^^ d))) = (s ^^ (c ^^ d)) := by decide
  exact he (bare e) (p e.2) (p (step e.1 e.2)) (q e.2) (q (step e.1 e.2))

theorem mask_invariance (p q : Mask) (i j : Axis) (x : Box240) :
    squareProduct (maskEdge p) i j x = squareProduct (maskEdge q) i j x := by
  rw [← change_mask p q, mask_product]

def flipParity : Axis → Bool × HistoryBits → Bool × HistoryBits
  | 0, r => (!r.1, r.2)
  | 1, r => (r.1, flipA r.2)
  | 2, r => (r.1, flipB r.2)

theorem step_parity (i : Axis) (x : Box240) :
    parity (step i x) = flipParity i (parity x) := by
  fin_cases i
  · exact (parity_step x).1
  · exact (parity_step x).2.1
  · exact (parity_step x).2.2

theorem bare_odd (i j : Axis) (hij : i ≠ j) (x : Box240) : oddFace bare i j x = true := by
  have ht : ∀ a b : Axis, a ≠ b → ∀ r,
      (bareBit a r ^^ bareBit b r ^^ bareBit a (flipParity b r) ^^
        bareBit b (flipParity a r)) = true := by decide
  simp only [oddFace, bare, step_parity]
  exact ht i j hij (parity x)

/-- R117, B40. Żadnego ograniczenia okresu ani przypięcia maski. -/
theorem signed_odd (p : Mask) (i j : Axis) (hij : i ≠ j) (x : Box240) :
    oddFace (maskEdge p) i j x = true := by
  rw [maskEdge, mask_parity, bare_odd _ _ hij]

theorem signed_product (p : Mask) (i j : Axis) (hij : i ≠ j) (x : Box240) :
    squareProduct (maskEdge p) i j x = -1 := by
  rw [squareProduct_eq, signed_odd _ _ _ hij]
  rfl

theorem signed_faces (p : Mask) : OddFaces (maskEdge p) :=
  fun a => signed_product p _ _ (next_ne a.2) a.1

/-- R117. Liczby ujemnych krawędzi są mocami zbiorów, lokalnie i globalnie. -/
def countNeg (s : EdgeSigns) : ℕ := (Finset.univ.filter fun e => s e = true).card

def faceNeg (s : EdgeSigns) (a : Face) : ℕ := ((boundary a).filter fun e => s e = true).card

def negWeight (s : EdgeSigns) (e : Edge) : ℝ := if s e then 1 else 0

def squareNeg (s : EdgeSigns) (i j : Axis) (x : Box240) : ℕ :=
  (s (i, x)).toNat + (s (j, x)).toNat +
    (s (i, step j x)).toNat + (s (j, step i x)).toNat

theorem mass_neg (s : EdgeSigns) : mass (negWeight s) = (countNeg s : ℝ) :=
  Finset.sum_boole (fun e => s e = true) _

theorem faceCost_neg (s : EdgeSigns) (a : Face) :
    faceCost (negWeight s) a = (faceNeg s a : ℝ) := by
  rw [faceCost_boundary]
  exact Finset.sum_boole (fun e => s e = true) _

theorem faceNeg_eq (s : EdgeSigns) (a : Face) :
    faceNeg s a = squareNeg s a.2 (nextAxis a.2) a.1 := by
  have hb (b : Bool) : (if b then (1 : ℝ) else 0) = (b.toNat : ℝ) := by
    cases b <;> simp
  have h := (faceCost_neg s a).symm
  simp only [faceCost, squareCost, negWeight, hb] at h
  unfold squareNeg
  exact_mod_cast h

/-- R117. Ujemny iloczyn jest równoważny jednej lub trzem ujemnym
krawędziom na brzegu. -/
theorem one_or_three (s : EdgeSigns) (a : Face) :
    faceProduct s a = -1 ↔ faceNeg s a = 1 ∨ faceNeg s a = 3 := by
  have hb : ∀ b c d e : Bool,
      sign (b ^^ c ^^ d ^^ e) = -1 ↔
      b.toNat + c.toNat + d.toNat + e.toNat = 1 ∨
      b.toNat + c.toNat + d.toNat + e.toNat = 3 := by decide
  rw [faceProduct, squareProduct_eq, faceNeg_eq]
  exact hb _ _ _ _

theorem odd_floor {s : EdgeSigns} (h : OddFaces s) : FaceFloor (negWeight s) := by
  intro a
  rw [faceCost_neg]
  rcases (one_or_three s a).mp (h a) with he | he <;> rw [he] <;> norm_num

/-- R117. Co najmniej 180 ujemnych spośród 720 dodatnio zorientowanych
krawędzi, dla każdego układu o iloczynie −1 na każdej ścianie. -/
theorem negative_bound (s : EdgeSigns) (h : OddFaces s) : 180 ≤ countNeg s := by
  have hmin := fewest_edges _ (odd_floor h)
  rw [mass_neg] at hmin
  exact_mod_cast hmin

/-- R117. Ostrość jest równoważna dokładnie jednej ujemnej krawędzi
na każdej ścianie. -/
theorem negative_eq_iff (s : EdgeSigns) (h : OddFaces s) :
    countNeg s = 180 ↔ ∀ a, faceNeg s a = 1 := by
  have he := floor_iff _ (odd_floor h)
  rw [mass_neg] at he
  simp only [Saturated, faceCost_neg] at he
  exact_mod_cast he

theorem masked_bound (p : Mask) : 180 ≤ countNeg (maskEdge p) :=
  negative_bound _ (signed_faces p)

theorem masked_eq_iff (p : Mask) :
    countNeg (maskEdge p) = 180 ↔ ∀ a, faceNeg (maskEdge p) a = 1 :=
  negative_eq_iff _ (signed_faces p)

/-- R117, B40. Jawny świadek. Kolejne bajty opisują warstwy z = 0,…,9.
Bit o numerze 4(x mod 2) + y zawiera wartość maski. -/
def witnessByte : Fin 10 → ℕ
  | 0 => 34
  | 1 => 108
  | 2 => 153
  | 3 => 99
  | 4 => 204
  | 5 => 147
  | 6 => 34
  | 7 => 108
  | 8 => 153
  | 9 => 147

def witnessMask (x : Box240) : Bool :=
  (witnessByte x.2.2).testBit (4 * (oddBit x.1).toNat + x.2.1.val)

theorem witness_pinned : witnessMask origin = false := by decide

/-- R117. Sprawdzenie obu parzystości X w 40 wierszach poprzecznych. -/
theorem witness_cell : ∀ i : Axis, ∀ u : Bool, ∀ y : Fin 4, ∀ z : Fin 10,
    squareNeg (maskEdge witnessMask) i (nextAxis i) (if u then 1 else 0, y, z) = 1 := by
  decide +kernel

/-- R117. Redukcja współrzędnej X do parzystości zachowuje wszystkie
bity na brzegu, także przy przejściu 5 → 0. -/
theorem witness_one (i : Axis) (x : Box240) :
    squareNeg (maskEdge witnessMask) i (nextAxis i) x = 1 := by
  let R (u v : Box240) := parity u = parity v ∧ u.2 = v.2
  have move (a : Axis) (u v : Box240) (h : R u v) : R (step a u) (step a v) := by
    refine ⟨by rw [step_parity, step_parity, h.1], ?_⟩
    fin_cases a <;> simp [step, stepX, stepY, stepZ, h.2]
  have same (u v : Box240) (h : R u v) : witnessMask u = witnessMask v := by
    have hu : oddBit u.1 = oddBit v.1 := congrArg Prod.fst h.1
    rw [witnessMask, witnessMask, hu, h.2]
  have edge (a : Axis) (u v : Box240) (h : R u v) :
      maskEdge witnessMask (a, u) = maskEdge witnessMask (a, v) := by
    simp only [maskEdge, switched, bare, h.1, same _ _ h, same _ _ (move a _ _ h)]
  let v : Box240 := (if oddBit x.1 then 1 else 0, x.2)
  have he : R x v := by
    have hp : ∀ b : Bool, oddBit (if b then (1 : Fin 6) else 0) = b := by decide
    exact ⟨Prod.ext (hp _).symm rfl, rfl⟩
  rw [squareNeg, edge i _ _ he, edge (nextAxis i) _ _ he,
    edge i _ _ (move _ _ _ he), edge (nextAxis i) _ _ (move _ _ _ he)]
  exact witness_cell i (oddBit x.1) x.2.1 x.2.2

theorem witness_count : countNeg (maskEdge witnessMask) = 180 := by
  apply (masked_eq_iff _).mpr
  intro a
  rw [faceNeg_eq]
  exact witness_one a.2 a.1

/-- R117. Z przypięciem początku osiągamy tę samą granicę co w klasie
wszystkich układów o ujemnych iloczynach na ścianach. -/
theorem sharp_bound :
    (∀ s : EdgeSigns, OddFaces s → 180 ≤ countNeg s) ∧
    ∃ p : Mask, p origin = false ∧ OddFaces (maskEdge p) ∧ countNeg (maskEdge p) = 180 :=
  ⟨negative_bound, witnessMask, witness_pinned, signed_faces _, witness_count⟩

/-! ### R117. Przeszkoda bilansowa B38 przy wagach binarnych -/

def back (i : Axis) (x : Box240) : Box240 := (stepPerm i).symm x

theorem step_back (i : Axis) (x : Box240) : step i (back i x) = x := by
  rw [← perm_step, back, Equiv.apply_symm_apply]

theorem back_step (i : Axis) (x : Box240) : back i (step i x) = x := by
  rw [← perm_step, back, Equiv.symm_apply_apply]

theorem step_back_comm (i j : Axis) (x : Box240) :
    step i (back j x) = back j (step i x) := by
  apply (stepPerm j).injective
  rw [perm_step, perm_step, step_comm j i, step_back, step_back]

def BinaryEdges (w : Weights) : Prop := ∀ e, w e = 0 ∨ w e = 1

/-- R117. Przy danej osi sumujemy wagi krawędzi wychodzącej i wchodzącej. -/
def incidence (w : Weights) (i : Axis) (x : Box240) : ℝ := w (i, x) + w (i, back i x)

def endsAt (w : Weights) (x : Box240) : ℝ := ∑ i, incidence w i x

/-- R117, B38. Różnica sum incydencji dwóch osi poprzecznych na obu końcach
krawędzi w kierunku i. Znak zależy od kolejności j i k. -/
def imbalance (w : Weights) (i j k : Axis) (x : Box240) : ℝ :=
  (incidence w j x + incidence w j (step i x)) -
    (incidence w k x + incidence w k (step i x))

def Balanced (w : Weights) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x, imbalance w i j k x = 0

/-- R117, B38. Niezrównoważoną krawędź można wskazać w jednej
z trzech rodzin cyklicznych XYZ, YZX, ZXY. -/
theorem cyclic_imbalance {w : Weights} (h : ¬ Balanced w) :
    ∃ i x, imbalance w i (nextAxis i) (nextAxis (nextAxis i)) x ≠ 0 := by
  by_contra! hz
  apply h
  intro i j k hij hik hjk x
  have ho : ∀ a b c : Axis, a ≠ b → a ≠ c → b ≠ c →
      (b = nextAxis a ∧ c = nextAxis (nextAxis a)) ∨
      (c = nextAxis a ∧ b = nextAxis (nextAxis a)) := by decide
  rcases ho i j k hij hik hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hz i x
  · have he := hz i x
    unfold imbalance at he ⊢
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm

theorem binary_bounds {w : Weights} (b : BinaryEdges w) (e : Edge) : 0 ≤ w e ∧ w e ≤ 1 := by
  rcases b e with he | he <;> rw [he] <;> norm_num

theorem negWeight_binary (s : EdgeSigns) : BinaryEdges (negWeight s) := by
  intro e
  unfold negWeight
  split <;> simp

/-- R117. Każda krawędź ma dwa końce, również na szwie torusa. -/
theorem ends_total (w : Weights) : (∑ x, endsAt w x) = 2 * mass w := by
  have he (i : Axis) : (∑ x, incidence w i x) = 2 * ∑ x, w (i, x) := by
    unfold incidence
    rw [Finset.sum_add_distrib, two_mul]
    exact congrArg ((∑ x, w (i, x)) + ·)
      (Equiv.sum_comp (stepPerm i).symm (fun x => w (i, x)))
  unfold endsAt mass
  rw [Finset.sum_comm, Fintype.sum_prod_type w, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => he i)

/-- R117. Dwie prostopadłe wybrane krawędzie przy jednym miejscu
leżałyby na brzegu wspólnej ściany, co wyklucza nasycenie. -/
theorem perpendicular_zero {w : Weights} (b : BinaryEdges w) (h : Saturated w)
    {i j : Axis} (hij : i ≠ j) (x : Box240) :
    incidence w i x = 0 ∨ incidence w j x = 0 := by
  have corners (y : Box240) :
      w (i, y) + w (j, y) ≤ 1 ∧ w (i, y) + w (j, step i y) ≤ 1 ∧
      w (i, step j y) + w (j, y) ≤ 1 ∧ w (i, step j y) + w (j, step i y) ≤ 1 := by
    have hs := saturated_square h hij y
    unfold squareCost at hs
    have h₁ := (binary_bounds b (i, y)).1
    have h₂ := (binary_bounds b (j, y)).1
    have h₃ := (binary_bounds b (i, step j y)).1
    have h₄ := (binary_bounds b (j, step i y)).1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h₁ := (corners x).1
  have h₂ := (corners (back i x)).2.1
  have h₃ := (corners (back j x)).2.2.1
  have h₄ := (corners (back i (back j x))).2.2.2
  rw [step_back] at h₂ h₃
  rw [step_back_comm j i, step_back, step_back] at h₄
  have hn := (binary_bounds b (j, x)).1
  have hp := (binary_bounds b (j, back j x)).1
  unfold incidence
  rcases b (i, x) with ha | ha
  · rcases b (i, back i x) with hb | hb
    · left
      rw [ha, hb, add_zero]
    · right
      linarith
  · right
    linarith

/-- R117, B38. Gdyby dwie wybrane krawędzie na osi i stykały się w x,
zerowe bilanse wymusiłyby po jednej krawędzi na przeciwległych bokach
kwadratu w pozostałych osiach j, k. To przeczy jego kosztowi jeden. -/
theorem balanced_incidence_le_one {w : Weights} (b : BinaryEdges w) (h : Saturated w)
    (hb : Balanced w) (i : Axis) (x : Box240) : incidence w i x ≤ 1 := by
  by_contra! hbig
  have hi : incidence w i x = 2 := by
    unfold incidence at hbig ⊢
    rcases b (i, x) with h₁ | h₁ <;> rcases b (i, back i x) with h₂ | h₂ <;> linarith
  let j := nextAxis i
  let k := nextAxis j
  have hij : i ≠ j := next_ne i
  have hik : i ≠ k := (by decide : ∀ a, a ≠ nextAxis (nextAxis a)) i
  have hjk : j ≠ k := next_ne j
  have force (a c : Axis) (ha : i ≠ a) (hc : i ≠ c) (hac : a ≠ c) :
      w (c, step a x) = 1 := by
    have hz := (perpendicular_zero b h hc x).resolve_left (by linarith)
    have he := hb a i c ha.symm hac hc x
    unfold imbalance at he
    rw [hi, hz] at he
    have hn := (binary_bounds b (i, step a x)).1
    have hm := (binary_bounds b (i, back i (step a x))).1
    have hl := (binary_bounds b (c, step a x)).2
    have hu := (binary_bounds b (c, back c (step a x))).2
    unfold incidence at he
    linarith
  have hs := saturated_square h hjk x
  unfold squareCost at hs
  rw [force k j hik hij hjk.symm, force j k hij hik hjk] at hs
  linarith [(binary_bounds b (j, x)).1, (binary_bounds b (k, x)).1]

theorem balanced_ends_le_one {w : Weights} (b : BinaryEdges w) (h : Saturated w)
    (hb : Balanced w) (x : Box240) : endsAt w x ≤ 1 := by
  rw [endsAt, Fin.sum_univ_three]
  have h₀ := balanced_incidence_le_one b h hb 0 x
  have h₁ := balanced_incidence_le_one b h hb 1 x
  have h₂ := balanced_incidence_le_one b h hb 2 x
  rcases perpendicular_zero b h (by decide : (0 : Axis) ≠ 1) x with h0 | h1
  · rcases perpendicular_zero b h (by decide : (1 : Axis) ≠ 2) x with h1 | h2 <;> linarith
  · rcases perpendicular_zero b h (by decide : (0 : Axis) ≠ 2) x with h0 | h2 <;> linarith

/-- R117, B38. Minimum binarne ma 360 końców. Zerowe bilanse
dopuszczałyby najwyżej 240. Wniosek nie mówi o pochodnej w czasie. -/
theorem binary_minimum_unbalanced (w : Weights) (b : BinaryEdges w) (h : FaceFloor w)
    (hm : mass w = 180) : ¬ Balanced w := by
  intro hb
  have hs := (floor_iff w h).mp hm
  have he : (∑ x, endsAt w x) ≤ ∑ _x : Box240, (1 : ℝ) :=
    Finset.sum_le_sum (fun x _ => balanced_ends_le_one b hs hb x)
  rw [ends_total, hm] at he
  norm_num [card_box240] at he

theorem minimum_unbalanced (s : EdgeSigns) (h : OddFaces s) (hm : countNeg s = 180) :
    ¬ Balanced (negWeight s) := by
  apply binary_minimum_unbalanced _ (negWeight_binary s) (odd_floor h)
  rw [mass_neg, hm]
  norm_num

/-- R117, B40. Jawny certyfikat granicy 180 wraz z przeszkodą bilansową. -/
theorem certified_minimum :
    countNeg (maskEdge witnessMask) = 180 ∧ ¬ Balanced (negWeight (maskEdge witnessMask)) :=
  ⟨witness_count, minimum_unbalanced _ (signed_faces _) witness_count⟩

/-- R117. Stała waga 1/4 nasyca granicę ze wszystkimi bilansami równymi zero.
Uzasadnia to rolę hipotezy binarności w B38. -/
theorem quarter_balanced :
    let w : Weights := fun _ => 1 / 4
    Saturated w ∧ mass w = 180 ∧ Balanced w ∧ ¬ BinaryEdges w := by
  let w : Weights := fun _ => 1 / 4
  have hs : Saturated w := by intro a; norm_num [faceCost, squareCost, w]
  refine ⟨hs, saturated_mass w hs, ?_, ?_⟩
  · intro i j k _ _ _ x
    norm_num [imbalance, incidence]
  · intro hb
    have he := hb (0, origin)
    norm_num at he

/-! ### R117. Algebraiczna realizacja znaków nakładań B40

Stałe łącza (1, i, i) są danymi. W bazie SEED wybieramy jawną ramę
na ośmiu klasach parzystości. Jej trzy operatory antykomutują parami.
Znaki wynikające z tej ramy są oddzielone od obiegu samych łączy.
-/

open SeedCore.L0_Seed

def link (i : Axis) : ℂ := if i = 0 then 1 else Complex.I

/-- R117. Na dowolnym kwadracie obieg samych łączy jest równy jeden. -/
theorem flat_links (i j : Axis) :
    link i * link j * star (link i) * star (link j) = 1 := by
  have he (k : Axis) : link k * star (link k) = 1 := by
    unfold link
    split <;> simp
  rw [show link i * link j * star (link i) * star (link j) =
    (link i * star (link i)) * (link j * star (link j)) by ring, he, he, mul_one]

def spinDot (u v : SeedPair) : ℂ := star u.1 * v.1 + star u.2 * v.2

def exchange (u : SeedPair) : SeedPair := (u.2, u.1)

/-- R117. Dwie operacje poprzeczne, Y dla `false` i Z dla `true`. -/
def skew (b : Bool) (u : SeedPair) : SeedPair :=
  let e : ℂ := if b then -1 else 1
  let c : ℂ := ↑(Real.sqrt 2 / 2)
  ((Complex.I * u.1 + e * u.2) * c, (-e * u.1 - Complex.I * u.2) * c)

theorem spinDot_neg (u v : SeedPair) : spinDot u (-v) = -spinDot u v := by
  simp [spinDot, add_comm]

theorem skew_adjoint (b : Bool) (u v : SeedPair) :
    spinDot (skew b u) v = -spinDot u (skew b v) := by
  cases b <;> simp [spinDot, skew] <;> ring

theorem skew_square (b : Bool) (u : SeedPair) : skew b (skew b u) = -u := by
  let c : ℂ := ↑(Real.sqrt 2 / 2)
  have hc : c ^ 2 = 1 / 2 := by
    have hr : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    unfold c
    rw [← Complex.ofReal_pow, hr]
    push_cast
    rfl
  have hf : c ^ 2 * (Complex.I ^ 2 - 1) = -1 := by
    rw [hc, Complex.I_sq]
    norm_num
  calc
    _ = (c ^ 2 * (Complex.I ^ 2 - 1) * u.1, c ^ 2 * (Complex.I ^ 2 - 1) * u.2) := by
      cases b <;> apply Prod.ext <;> simp only [skew, c, Bool.false_eq_true, ite_false,
        ite_true] <;> ring
    _ = -u := by rw [hf]; apply Prod.ext <;> simp

theorem skew_isometry (b : Bool) (u v : SeedPair) :
    spinDot (skew b u) (skew b v) = spinDot u v := by
  rw [skew_adjoint, skew_square, spinDot_neg, neg_neg]

theorem skew_exchange (b : Bool) (u : SeedPair) :
    skew b (exchange u) = -exchange (skew b u) := by
  apply Prod.ext <;> simp [exchange, skew] <;> ring

theorem skew_anticommute (u : SeedPair) :
    skew true (skew false u) = -skew false (skew true u) := by
  apply Prod.ext <;> simp [skew] <;> ring_nf <;> simp [Complex.I_sq]

theorem exchange_overlap (u : SeedPair) : spinDot u (exchange u) = ↑(blochX u) := by
  apply Complex.ext <;> simp [spinDot, exchange, blochX] <;> ring

theorem skew_overlap (u : SeedPair) (b : Bool) :
    spinDot u (skew b u) = Complex.I *
      ↑((Real.sqrt 2 / 2) * ((blochC u).re + (if b then -(blochC u).im else (blochC u).im))) := by
  cases b <;> apply Complex.ext <;> simp [spinDot, skew, blochC] <;> ring

/-- R117. Dodatnia karta referencji w konwencji SEED. -/
def PositiveReference (u : SeedPair) : Prop :=
  normSq u = 1 ∧ 3 * blochX u ^ 2 = 1 ∧ 0 < blochX u ∧
  0 < (blochC u).re ∧ (blochC u).im = 0

theorem positive_skew {u : SeedPair} (h : PositiveReference u) (b : Bool) :
    spinDot u (skew b u) = Complex.I * ↑(blochX u) := by
  obtain ⟨hn, hx, hp, hc, hi⟩ := h
  have hr := bloch_radius_identity u
  rw [hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hi] at hr
  have he : (blochC u).re ^ 2 = (Real.sqrt 2 * blochX u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  have hs : (blochC u).re = Real.sqrt 2 * blochX u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · exact he
    · have hpos : 0 < Real.sqrt 2 * blochX u := by positivity
      linarith
  have ht : Real.sqrt 2 / 2 * (blochC u).re = blochX u := by
    rw [hs]
    linear_combination blochX u / 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [skew_overlap, hi, neg_zero, ite_self, add_zero, ht]

theorem exchange_reverse (u : SeedPair) : spinDot (exchange u) u = ↑(blochX u) := by
  rw [← exchange_overlap]
  simp [spinDot, exchange, add_comm]

theorem skew_reverse (b : Bool) (u : SeedPair) : spinDot (skew b u) u = -spinDot u (skew b u) :=
  skew_adjoint b u u

theorem exchange_skew_overlap (b : Bool) (u : SeedPair) :
    spinDot (exchange u) (skew b (exchange u)) = -spinDot u (skew b u) := by
  rw [skew_exchange, spinDot_neg]
  simp [spinDot, exchange, add_comm]

theorem cross_skew_overlap (u : SeedPair) :
    spinDot (skew false u) (skew true (skew false u)) = -spinDot u (skew true u) := by
  rw [skew_anticommute, spinDot_neg, skew_isometry]

def frame (u : SeedPair) (r : Bool × HistoryBits) : SeedPair :=
  let v := if r.1 then exchange u else u
  let w := if r.2.1 then skew false v else v
  if r.2.2 then skew true w else w

/-- R117, B40. Bezpośrednie obliczenie tablicy bazowej dla ustalonej ramy,
bez przesłanki o znakach nakładań. -/
theorem frame_overlap {u : SeedPair} (h : PositiveReference u) (i : Axis) (r : Bool × HistoryBits) :
    star (link i) * spinDot (frame u r) (frame u (flipParity i r)) =
      (sign (bareBit i r) : ℂ) * ↑(blochX u) := by
  rcases r with ⟨a, b, c⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Axis, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases hi with rfl | rfl | rfl <;> cases a <;> cases b <;> cases c <;>
    simp [frame, flipParity, flipA, flipB, bareBit, link, sign, skew_isometry,
      exchange_overlap, exchange_reverse, skew_reverse, exchange_skew_overlap,
      cross_skew_overlap, positive_skew h, ← mul_assoc]

/-- R117. Zmiana znaku w miejscu nie zmienia transportu. -/
def signedFrame (u : SeedPair) (p : Mask) (x : Box240) : SeedPair :=
  if p x then -frame u (parity x) else frame u (parity x)

/-- R117. Zmiana maski zachowuje normę i oba odczyty SEED w każdym
miejscu, niezależnie od parzystości samej maski. -/
theorem signedFrame_data (u : SeedPair) (p : Mask) (x : Box240) :
    let v := frame u (parity x)
    let w := signedFrame u p x
    normSq w = normSq v ∧ blochX w = blochX v ∧ blochC w = blochC v := by
  simp only [signedFrame]
  split
  · refine ⟨by simp [normSq], by simp [blochX], ?_⟩
    simp [blochC]
    ring
  · exact ⟨rfl, rfl, rfl⟩

def overlap (z : Box240 → SeedPair) (e : Edge) : ℂ :=
  star (link e.1) * spinDot (z e.2) (z (step e.1 e.2))

theorem signed_spinDot (a b : Bool) (u v : SeedPair) :
    spinDot (if a then -u else u) (if b then -v else v) =
      (sign (a ^^ b) : ℂ) * spinDot u v := by
  cases a <;> cases b <;> simp [spinDot, sign, add_comm]

/-- R117, B40. Dla każdej maski zasada zmiany znaku na obu końcach
daje dokładnie rzeczywiste nakładanie ±X po stałym transporcie. -/
theorem arbitrary_overlap {u : SeedPair} (h : PositiveReference u) (p : Mask) (e : Edge) :
    overlap (signedFrame u p) e = (sign (maskEdge p e) : ℂ) * ↑(blochX u) := by
  rcases e with ⟨i, x⟩
  simp only [overlap, signedFrame, signed_spinDot, step_parity, maskEdge, switched,
    bare, sign_xor (bareBit _ _) _, Int.cast_mul]
  rw [mul_left_comm, frame_overlap h]
  ring

theorem overlap_negative_iff {u : SeedPair} (h : PositiveReference u) (p : Mask) (e : Edge) :
    (overlap (signedFrame u p) e).re < 0 ↔ maskEdge p e = true := by
  rw [arbitrary_overlap h]
  have hx := h.2.2.1
  cases maskEdge p e <;> simp [sign, hx, hx.not_gt]

/-- R117. Iloczyn czterech rzeczywistych nakładań na ścianie wynosi −X⁴,
przy obiegu samych łączy równym 1 z `flat_links`. -/
theorem overlap_product {u : SeedPair} (h : PositiveReference u) (p : Mask)
    (i j : Axis) (hij : i ≠ j) (x : Box240) :
    let g := overlap (signedFrame u p)
    g (i, x) * g (j, x) * g (i, step j x) * g (j, step i x) = -(↑(blochX u) : ℂ) ^ 4 := by
  have he := congrArg (fun a : ℤ => (a : ℂ)) (signed_product p i j hij x)
  simp only [squareProduct, Int.cast_mul, Int.cast_neg, Int.cast_one] at he
  simp only [arbitrary_overlap h]
  linear_combination (↑(blochX u) : ℂ) ^ 4 * he

/-- R117. Dodatnia karta jest niepusta. Normalizujemy rzeczywistą parę
(√2 + √3, 1) i używamy tożsamości promienia z L0. -/
theorem positive_reference_exists : ∃ u : SeedPair, PositiveReference u := by
  let a := Real.sqrt 2 + Real.sqrt 3
  let n := Real.sqrt (a ^ 2 + 1)
  have ha : 0 < a := by unfold a; positivity
  have hn : 0 < n := by unfold n; positivity
  have hn2 : n ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have ha2 : a ^ 2 - 1 = Real.sqrt 2 * (2 * a) := by
    unfold a
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) -
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  let u : SeedPair := (↑(a / n), ↑(1 / n))
  have hu : normSq u = 1 := by
    simp only [u, normSq, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
    rw [← add_div, one_pow, ← hn2, div_self (by positivity)]
  have he : blochX u = 2 * (a / n * (1 / n)) := by simp [u, blochX]
  have hx : 0 < blochX u := by rw [he]; positivity
  have hi : (blochC u).im = 0 := by simp [u, blochC]
  have hc : (blochC u).re = Real.sqrt 2 * blochX u := by
    rw [he]
    simp only [u, blochC, Complex.star_def, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.sub_re, Complex.add_im, Complex.sub_im, add_zero, zero_mul, sub_zero]
    field_simp
    linarith
  refine ⟨u, hu, ?_, hx, by rw [hc]; positivity, hi⟩
  have hr := bloch_radius_identity u
  rw [hu, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hc, hi] at hr
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination hr - blochX u ^ 2 * h2

/-- R117. Liczymy krawędzie o ujemnej części rzeczywistej nakładania.
W ustalonej ramie każde nakładanie jest rzeczywiste. -/
def negativeOverlaps (z : Box240 → SeedPair) : ℕ :=
  (Finset.univ.filter fun e => (overlap z e).re < 0).card

theorem overlap_count {u : SeedPair} (h : PositiveReference u) (p : Mask) :
    negativeOverlaps (signedFrame u p) = countNeg (maskEdge p) := by
  simp only [negativeOverlaps, countNeg, overlap_negative_iff h]

/-- R117. W opisanej ramie ze stałym transportem minimum liczby
ujemnych nakładań po wszystkich przypiętych maskach wynosi dokładnie 180. -/
theorem overlap_minimum {u : SeedPair} (h : PositiveReference u) :
    IsLeast {k : ℕ | ∃ p : Mask, p origin = false ∧
        negativeOverlaps (signedFrame u p) = k} 180 := by
  constructor
  · exact ⟨witnessMask, witness_pinned, (overlap_count h _).trans witness_count⟩
  · rintro k ⟨p, _, rfl⟩
    rw [overlap_count h]
    exact masked_bound p

/-! ### R114. Przeniesienie liczenia na tablice po redukcji faz do znaków -/

/-- R114. Tablica jest przypięta, stała na klasach parzystości i w każdym
miejscu różni się od ustalonej ramy co najwyżej znakiem. -/
abbrev SignArray (u : SeedPair) := {z : Box240 → SeedPair //
    z origin = u ∧ (∀ x y, parity x = parity y → z x = z y) ∧
    ∀ x, z x = frame u (parity x) ∨ z x = -frame u (parity x)}

theorem frame_origin (u : SeedPair) : frame u (parity origin) = u := rfl

theorem spinDot_self (u : SeedPair) : spinDot u u = ↑(normSq u) := by
  apply Complex.ext <;>
    simp [spinDot, normSq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem frame_unit {u : SeedPair} (h : normSq u = 1) (r : Bool × HistoryBits) :
    normSq (frame u r) = 1 := by
  have he (v : SeedPair) : spinDot (exchange v) (exchange v) = spinDot v v := by
    simp [spinDot, exchange, add_comm]
  have hw : spinDot (frame u r) (frame u r) = spinDot u u := by
    rcases r with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> simp [frame, skew_isometry, he]
  rw [spinDot_self, spinDot_self, h] at hw
  exact Complex.ofReal_injective hw

theorem frame_ne_neg {u : SeedPair} (h : normSq u = 1) (r : Bool × HistoryBits) :
    -frame u r ≠ frame u r := by
  intro he
  have ht := spinDot_neg (frame u r) (frame u r)
  rw [he, spinDot_self, frame_unit h] at ht
  norm_num at ht

def chooseArray (u : SeedPair) (p : Choices) : SignArray u :=
  ⟨signedFrame u p.val, by
    refine ⟨?_, ?_, ?_⟩
    · simp [signedFrame, p.property.1, frame_origin]
    · intro x y he
      simp only [signedFrame, p.property.2 x y he, he]
    · intro x
      unfold signedFrame
      split <;> simp⟩

def readArray (u : SeedPair) (z : SignArray u) : Choices :=
  ⟨fun x => decide (z.val x ≠ frame u (parity x)), by
    refine ⟨?_, ?_⟩
    · simp [z.property.1, frame_origin]
    · intro x y he
      simp only [z.property.2.1 x y he, he]⟩

/-- R114, B36. Niezerowość ramy jednostkowej pozwala odzyskać znak
w każdym miejscu i daje bijekcję masek z tablicami. -/
def arrayEquiv {u : SeedPair} (h : normSq u = 1) : Choices ≃ SignArray u where
  toFun := chooseArray u
  invFun := readArray u
  left_inv p := by
    apply Subtype.ext
    funext x
    simp only [readArray, chooseArray, signedFrame]
    rcases Bool.eq_false_or_eq_true (p.val x) with he | he <;> simp [he, frame_ne_neg h]
  right_inv z := by
    apply Subtype.ext
    funext x
    simp only [chooseArray, readArray, signedFrame]
    rcases z.property.2.2 x with he | he <;> simp [he, frame_ne_neg h]

/-- R114, B36. Po redukcji do znaków nad ramą jednostkową istnieje 128 tablic. -/
theorem array_count {u : SeedPair} (h : normSq u = 1) : Nat.card (SignArray u) = 128 :=
  (Nat.card_congr (arrayEquiv h)).symm.trans sign_counts.2.2

/-! ### R114, R115, R117. Porównanie klas masek na tej samej ramie -/

/-- R114, R117. Dla okresu dzielącego dwa znaki na kolejnych krawędziach
w obu osiach poprzecznych są przeciwne. -/
theorem transverse_alternation (p : Choices) (i : Axis) (hi : i ≠ 0) (x : Box240) :
    maskEdge p.val (i, step i x) = !maskEdge p.val (i, x) := by
  have he : ∀ a : Axis, a ≠ 0 → ∀ r, bareBit a (flipParity a r) = !bareBit a r := by decide
  have hx := (period_two_iff p.val).mp p.property.2 i x
  simp only [maskEdge, switched, bare, step_parity, he i hi, hx]
  rw [Bool.xor_comm (p.val (step i x))]
  simp

theorem transverse_sum (p : Choices) (i : Axis) (hi : i ≠ 0) :
    (∑ x, (sign (maskEdge p.val (i, x)) : ℝ)) = 0 := by
  have hs (b : Bool) : (sign (!b) : ℝ) = -(sign b : ℝ) := by cases b <;> simp [sign]
  have he := sum_step (fun x => (sign (maskEdge p.val (i, x)) : ℝ)) i
  simp only [transverse_alternation p i hi, hs, Finset.sum_neg_distrib] at he
  linarith

/-- R114, R115. Cztery przesunięcia poprzeczne odczytują wszystkie
cztery iloczyny po jednym razie w każdym miejscu. -/
theorem longitudinal_sum (p : Choices) :
    (∑ x, (sign (maskEdge p.val (0, x)) : ℝ)) = 60 * (degree (drift p.val) : ℝ) := by
  let d := drift p.val
  let g (x : Box240) := (sign (d (parity x).2) : ℝ)
  have he (x : Box240) : (sign (maskEdge p.val (0, x)) : ℝ) = g x := by
    have hs := orientation_read p x
    rw [← sign_xor] at hs
    simpa [g, d, maskEdge, switched, bare, bareBit, step] using congrArg (fun z : ℤ => (z : ℝ)) hs
  have hd (b : HistoryBits) :
      sign (d b) + sign (d (flipA b)) + sign (d (flipB b)) + sign (d (flipA (flipB b))) =
      degree d := by
    rcases b with ⟨a, c⟩
    cases a <;> cases c <;>
      simp [degree, HistoryBits, Fintype.sum_prod_type, flipA, flipB] <;> ring
  have hg (x : Box240) :
      g x + g (stepY x) + g (stepZ x) + g (stepY (stepZ x)) = (degree d : ℝ) := by
    unfold g
    rw [(parity_step _).2.1, (parity_step (stepZ x)).2.1, (parity_step x).2.2]
    exact_mod_cast hd (parity x).2
  have hy : (∑ x, g (stepY x)) = ∑ x, g x := sum_step g 1
  have hz : (∑ x, g (stepZ x)) = ∑ x, g x := sum_step g 2
  have hyz : (∑ x, g (stepY (stepZ x))) = ∑ x, g (stepY x) :=
    sum_step (fun x => g (stepY x)) 2
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset Box240) = Finset.univ)
    (fun x _ => hg x)
  simp only [Finset.sum_add_distrib, hyz, hy, hz, Finset.sum_const, Finset.card_univ,
    card_box240, nsmul_eq_mul] at hsum
  push_cast at hsum
  simp only [he]
  change (∑ x, g x) = 60 * (degree d : ℝ)
  linarith

/-- R114, R115, R117. Dokładna zależność między sumą czterech zwrotów
a liczbą ujemnych nakładań w tej samej ramie. To rachunek znaków. -/
theorem period_two_count (p : Choices) :
    (countNeg (maskEdge p.val) : ℤ) = 360 - 30 * degree (drift p.val) := by
  let s := maskEdge p.val
  have hm (e : Edge) : (sign (s e) : ℝ) = 1 - 2 * negWeight s e := by
    unfold negWeight
    cases s e <;> norm_num [sign]
  have he : (∑ e, (sign (s e) : ℝ)) = 720 - 2 * (countNeg s : ℝ) := by
    simp only [hm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ _e : Edge, (1 : ℝ)) - 2 * mass (negWeight s) = _
    rw [mass_neg]
    norm_num [torus_counts.1]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three] at he
  unfold s at he
  rw [longitudinal_sum, transverse_sum _ _ (by decide : (1 : Axis) ≠ 0),
    transverse_sum _ _ (by decide : (2 : Axis) ≠ 0)] at he
  have hc : (countNeg (maskEdge p.val) : ℝ) = 360 - 30 * (degree (drift p.val) : ℝ) := by
    linarith
  exact_mod_cast hc

/-- R114, R117. Minimum 180 wymaga wyjścia poza 128 masek okresu
dzielącego dwa. W tej rodzinie dolna granica to 240. -/
theorem period_two_bound (p : Choices) : 240 ≤ countNeg (maskEdge p.val) := by
  have hd : ∀ d : Orientations, degree d ≤ 4 := by decide
  have he := period_two_count p
  have ht := hd (drift p.val)
  omega

theorem witness_not_period_two : ¬ PeriodTwo witnessMask := by
  intro h
  have he : 240 ≤ countNeg (maskEdge witnessMask) :=
    period_two_bound ⟨witnessMask, witness_pinned, h⟩
  rw [witness_count] at he
  omega

/-- R114, R117. Maska stała osiąga 240. -/
theorem periodic_minimum : IsLeast {k : ℕ | ∃ p : Choices,
    countNeg (maskEdge p.val) = k} 240 := by
  constructor
  · let p : Choices := ⟨fun _ => false, rfl, fun _ _ _ => rfl⟩
    refine ⟨p, ?_⟩
    have hd : degree (drift p.val) = 4 := by unfold p; decide
    have h := period_two_count p
    rw [hd] at h
    omega
  · rintro k ⟨p, rfl⟩
    exact period_two_bound p

/-- R115, R117. Każda z 48 masek sumy zero ma 360 znaków ujemnych
w tej ramie i odwrotnie. -/
theorem zero_sum_iff_360 (p : Choices) :
    degree (drift p.val) = 0 ↔ countNeg (maskEdge p.val) = 360 := by
  have h := period_two_count p
  omega

end SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs
end

noncomputable section

namespace SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs

open SeedCore.L0_Seed SeedCore.L2_Memory240

/-! ### R113, R114, R117. Ta sama rodzina przygotowań w obu konwencjach znaków -/

/-- R114. Maska przejścia od ramy podniesionej z czterech słów
do ramy opisanej przez trzy kroki. Zależy wyłącznie od trzech parzystości. -/
def convention (r : Bool × HistoryBits) : Bool :=
  (r.1 && r.2.1) ^^ (r.2.2 && !(r.1 ^^ r.2.1))

theorem transverse_steps (v : SeedPair) :
    skew false v = Phase.transverse v ∧
    skew true v = (-Complex.I) • (Phase.transverse v).swap ∧
    Phase.transverse v.swap = -(Phase.transverse v).swap ∧
    Phase.transverse (Phase.transverse v) = -v := by
  have ht : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    have a := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have b := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (1 / 2), Real.sqrt_nonneg 2]
  have hs : (↑(Real.sqrt (1 / 2)) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext1 <;> simp only [skew, Phase.transverse, Bool.false_eq_true, ↓reduceIte, ht] <;> ring
  · change skew true v = (-Complex.I * (Phase.transverse v).2, -Complex.I * (Phase.transverse v).1)
    ext1 <;> simp only [skew, Phase.transverse, ↓reduceIte, ht] <;>
      ring_nf <;> rw [Complex.I_sq] <;> ring
  · ext1 <;> simp [Phase.transverse] <;> ring
  · ext1 <;> simp only [Phase.transverse, Prod.fst_neg, Prod.snd_neg] <;> ring_nf <;> rw [Complex.I_sq, hs] <;> ring

theorem frame_parity (u : SeedPair) (r : Bool × HistoryBits) :
    frame u r = Phase.bitSign (convention r) •
      ((if r.2.2 then Complex.I else (1 : ℂ)) •
        Phase.vertex u (r.1 ^^ r.2.2, r.2.1 ^^ r.2.2)) := by
  have a (v : SeedPair) := (transverse_steps v).1
  have b (v : SeedPair) := (transverse_steps v).2.1
  have c (v : SeedPair) := (transverse_steps v).2.2.1
  have d (v : SeedPair) := (transverse_steps v).2.2.2
  have e (v : SeedPair) : Phase.transverse (-v) = -Phase.transverse v := by
    ext1 <;> simp [Phase.transverse] <;> ring
  rcases r with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;>
    simp [frame, convention, Phase.bitSign, Phase.vertex, exchange, a, b, c, d, e,
      show ∀ v : SeedPair, (v.2,v.1) = v.swap from fun _ => rfl]

theorem same_frame (u : SeedPair) (x : Box240) :
    frame u (parity x) = Phase.bitSign (convention (parity x)) • Phase.lifted u x := by
  have eqpar (i j : ℕ) :
      (decide (i % 2 = 1) ^^ decide (j % 2 = 1)) = decide ((i+j) % 2 = 1) := by
    by_cases h : i % 2 = 1 <;> by_cases k : j % 2 = 1 <;>
      simp [h,k] <;> omega
  rw [frame_parity]
  simp [parity, oddBit, Phase.lifted, Phase.lastPhase, locate240, route240, eqpar]

/-- R114. Przełączenie maski pomiędzy zapisami zachowuje przypięcie. -/
def translate (p : Mask) (x : Box240) : Bool := p x ^^ convention (parity x)

theorem translate_twice (p : Mask) : translate (translate p) = p := by
  funext x
  simp [translate]

theorem translate_pinned (p : Mask) : translate p origin = p origin := by
  change (p origin ^^ false) = p origin
  simp

theorem same_field (u : SeedPair) (p : Mask) :
    signedFrame u p = Phase.signedField (Phase.lifted u) (translate p) := by
  funext x
  rw [signedFrame, same_frame, Phase.signedField, translate]
  cases p x <;> cases convention (parity x) <;> simp [Phase.bitSign]

variable {u : SeedPair} {κ q : ℝ} {v : Box240 → SeedPair}

/-- R114. Na ramie R113 wszystkie tablice z odpowiednimi odczytami
i zerowym prądem odpowiadają dokładnie maskom przypiętym w początku.
Nie zakładamy jeszcze zredukowanego okresu. -/
theorem prepared_iff_masks (h : Phase.Reference u) (hk : κ ≠ 0) (hq : q ≠ 0) :
    Phase.Prepared origin κ q Phase.boxTransport (Phase.lifted u) v ↔
      ∃ p : Mask, p origin = false ∧ v = signedFrame u p := by
  obtain ⟨hs,hl⟩ := Phase.lifted_frame h
  constructor
  · intro hv
    obtain ⟨p,hp,_⟩ := Phase.free_signs Phase.box_connected hs hl hk hq hv
    refine ⟨translate p.val,(translate_pinned _).trans p.property,?_⟩
    rw [same_field, translate_twice, hp]
  · rintro ⟨p,hp,rfl⟩
    rw [same_field]
    exact Phase.free_start hs ⟨translate p,(translate_pinned _).trans hp⟩ κ q

theorem array_period_iff (h : normSq u = 1) (p : Mask) :
    Phase.ConstantOnClasses parity (signedFrame u p) ↔ PeriodTwo p := by
  constructor
  · intro hper x y e
    have hh := hper x y e
    simp only [signedFrame, e] at hh
    cases ex : p x <;> cases ey : p y <;>
      simp [ex, ey, frame_ne_neg h, (frame_ne_neg h _).symm] at hh ⊢
  · intro hp x y e
    simp only [signedFrame, hp x y e, e]

/-- R117. Dla rzeczywistych przygotowań R113 minimum bez dodatkowego
okresu wynosi 180. Ograniczenie do ośmiu klas parzystości podnosi je do 240.
Liczymy znaki nakładań, bez jakiejkolwiek hipotezy o energii lub ruchu. -/
theorem prepared_minima (h : PositiveReference u) (hk : κ ≠ 0) (hq : q ≠ 0) :
    IsLeast {k : ℕ | ∃ v, Phase.Prepared origin κ q Phase.boxTransport (Phase.lifted u) v ∧
      negativeOverlaps v = k} 180 ∧
    IsLeast {k : ℕ | ∃ v, Phase.Prepared origin κ q Phase.boxTransport (Phase.lifted u) v ∧
      Phase.ConstantOnClasses parity v ∧ negativeOverlaps v = k} 240 := by
  have hr : Phase.Reference u := ⟨h.1,h.2.1,h.2.2.2.2⟩
  have prep (p : Mask) (hp : p origin = false) :=
    (prepared_iff_masks hr hk hq (v := signedFrame u p)).mpr ⟨p,hp,rfl⟩
  refine ⟨⟨⟨_,prep witnessMask witness_pinned,(overlap_count h _).trans witness_count⟩,?_⟩,
    ⟨?_,?_⟩⟩
  · rintro k ⟨w,hw,rfl⟩
    obtain ⟨p,_,rfl⟩ := (prepared_iff_masks hr hk hq).mp hw
    rw [overlap_count h]
    exact masked_bound p
  · obtain ⟨p,hp⟩ := periodic_minimum.1
    exact ⟨_,prep _ p.property.1,(array_period_iff h.1 _).mpr p.property.2,
      (overlap_count h _).trans hp⟩
  · rintro k ⟨w,hw,he,rfl⟩
    obtain ⟨p,hp,rfl⟩ := (prepared_iff_masks hr hk hq).mp hw
    rw [overlap_count h]
    exact period_two_bound ⟨p,hp,(array_period_iff h.1 p).mp he⟩

/-- R114. Rachunek 128 przypiętych znaków dotyczy dokładnie przygotowań
o okresie dzielącym dwa, także w opisie przez zanik prądów na siatce. -/
theorem prepared_count_128 (h : Phase.Reference u) (hk : κ ≠ 0) (hq : q ≠ 0) :
    Nat.card {v : Box240 → SeedPair //
      Phase.Prepared origin κ q Phase.boxTransport (Phase.lifted u) v ∧
      Phase.ConstantOnClasses parity v} = 128 := by
  obtain ⟨hs,hl⟩ := Phase.lifted_frame h
  have ht : Phase.ConstantOnClasses parity (Phase.lifted u) := by
    intro x y he
    have e := (same_frame u x).symm.trans ((congrArg (frame u) he).trans (same_frame u y))
    rw [he] at e
    cases hbit : convention (parity y) <;> simpa [Phase.bitSign, hbit] using e
  have hp : Function.Surjective parity := by
    rintro ⟨a,b⟩
    exact ⟨_,parity_representative a b⟩
  rw [Phase.class_count origin Phase.box_connected hs hl hk hq ht hp, Nat.card_eq_fintype_card]
  decide

end SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs

end

noncomputable section

namespace SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs

open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry SeedCore.L2_Memory240

/-! ### R115 · B32. Sześć kwadratów cięciw w jednej czwórce

Parametry są zadane w jednej chwili. Zależność od znaków można rozstrzygnąć
bez wyboru równania zmieniającego te parametry w czasie. -/

/-- R115. Współrzędne (X, Im C, Re C). Pierwsza zamiana neguje obie
współrzędne poprzeczne, druga neguje X i wymienia współrzędne poprzeczne. -/
def viewWord (v y z : ℝ) (p : HistoryBits) : ℝ × ℝ × ℝ :=
  let a := if p.1 then -y else y
  let b := if p.1 then -z else z
  if p.2 then (-v, b, a) else (v, a, b)

/-- R115. Rzeczywista realizacja na parach R113, również poza płaszczyzną Im C = 0. -/
theorem word_direction (u : SeedPair) (p : HistoryBits) :
    direction (Phase.vertex u p) = viewWord (blochX u) (blochC u).im (blochC u).re p := by
  obtain ⟨_,xt,ct⟩ := Phase.transverse_profile u
  obtain ⟨_,xs,cs,_⟩ := Phase.swap_profile u
  obtain ⟨_,xw,cw,_⟩ := Phase.swap_profile (Phase.transverse u)
  rcases p with ⟨i,j⟩
  cases i <;> cases j <;> simp [Phase.vertex, viewWord, direction, xw, cw, xs, cs, xt, ct,
    Complex.mul_re, Complex.mul_im]

def sqDist (p q : ℝ × ℝ × ℝ) : ℝ :=
  (p.1-q.1)^2 + (p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2

/-- R115. Kwadrat odległości w użytej karcie jest dokładnie chordSq z L0. -/
theorem word_distance (u w : SeedPair) (p q : HistoryBits) :
    sqDist (viewWord (blochX u) (blochC u).im (blochC u).re p)
      (viewWord (blochX w) (blochC w).im (blochC w).re q) =
      chordSq (Phase.vertex u p) (Phase.vertex w q) := by
  rw [← word_direction, ← word_direction]
  exact (Phase.chord_gram _ _).1

def chords (u w r s : ℝ × ℝ × ℝ) (A B D : ℝ) : Prop :=
  sqDist u w = 8/3 ∧ sqDist u r = 8/3-A ∧ sqDist u s = 8/3+B ∧
  sqDist w r = 8/3+A ∧ sqDist w s = 8/3-B ∧ sqDist r s = D

/-- R115 · B32. Trzy lokalne rzędne mają wspólny kwadrat. Wartości a, b, c
mogą różnić się znakami. Ostatniej odległości nie zakładamy z góry. -/
theorem local_chords {v z a b c : ℝ} (hv : 3*v^2 = 1)
    (ha : a^2+z^2 = 1-v^2) (hb : b^2+z^2 = 1-v^2) (hc : c^2+z^2 = 1-v^2)
    (p : HistoryBits) :
    chords (viewWord v a z p) (viewWord v a z (flipA p))
      (viewWord v b z (flipB p)) (viewWord v c z (flipAB p))
      (2*(a+b)*z) (2*(a+c)*z) ((b+c)^2+4*z^2) := by
  rcases p with ⟨i,j⟩
  cases i <;> cases j <;>
    simp [chords, flipA, flipB, flipAB, viewWord, sqDist] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hv,ha,hb,hc]

/-- R115. Przy wspólnej rzędnej odchylenia od 8/3 to 0 i ±4yz. -/
theorem six_lengths {v y z : ℝ} (hv : 3*v^2 = 1) (hy : y^2+z^2 = 1-v^2)
    (p : HistoryBits) :
    chords (viewWord v y z p) (viewWord v y z (flipA p))
      (viewWord v y z (flipB p)) (viewWord v y z (flipAB p)) (4*y*z) (4*y*z) (8/3) := by
  have h := local_chords hv hy hy hy p
  rw [show 2*(y+y)*z = 4*y*z by ring, show (y+y)^2+4*z^2 = 8/3 by linarith] at h
  exact h

/-- R115. Foremność to wspólna wartość sześciu kwadratów odległości. -/
def equichord (u w r s : ℝ × ℝ × ℝ) : Prop :=
  ∃ D, sqDist u w = D ∧ sqDist u r = D ∧ sqDist u s = D ∧
    sqDist w r = D ∧ sqDist w s = D ∧ sqDist r s = D

/-- R115. Kryterium obejmuje również przypadki z = 0 lub a = 0. -/
theorem local_regular_iff {v z a b c : ℝ} (hv : 3*v^2 = 1)
    (ha : a^2+z^2 = 1-v^2) (hb : b^2+z^2 = 1-v^2) (hc : c^2+z^2 = 1-v^2)
    (p : HistoryBits) :
    equichord (viewWord v a z p) (viewWord v a z (flipA p))
      (viewWord v b z (flipB p)) (viewWord v c z (flipAB p)) ↔
      b = c ∧ (z = 0 ∨ b = -a) := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := local_chords hv ha hb hc p
  unfold equichord
  simp only [e₁,e₂,e₃,e₄,e₅,e₆]
  constructor
  · rintro ⟨D, rfl, t, _, _, _, s⟩
    have eq : (b-c)^2 = 0 := by linarith only [hb,hc,hv,s]
    have zero : (a+b)*z = 0 := by linarith only [t]
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp eq), ?_⟩
    rcases mul_eq_zero.mp zero with ab|zz
    · exact Or.inr (by linarith)
    · exact Or.inl zz
  · rintro ⟨rfl,h⟩
    refine ⟨8/3, rfl, ?_, ?_, ?_, ?_, by linarith only [hv,hb]⟩
    all_goals rcases h with e|e <;> rw [e] <;> ring

/-- R115. Wspólny moduł rzędnej, znak wybrany dla wiersza wzdłuż X. -/
def ordinate (y : ℝ) (i : Bool) : ℝ := if i then -y else y

/-- R115. Na każdym z 240 miejsc bierzemy słowo z tego samego adresowania L2.
Jest to rodzina geometryczna, bez określenia zależności parametrów od czasu. -/
def signView (v y z : ℝ) (d : Orientations) (x : Box240) : ℝ × ℝ × ℝ :=
  viewWord v (ordinate y (d (parity x).2)) z (locate240 x).1

def regularAt (v y z : ℝ) (d : Orientations) (x : Box240) : Prop :=
  let f := signView v y z d
  equichord (f x) (f (stepX x)) (f (stepY x)) (f (stepZ x))

theorem ordinate_normal {v y z : ℝ} (hy : y^2+z^2 = 1-v^2) (i : Bool) :
    (ordinate y i)^2+z^2 = 1-v^2 := by
  cases i <;> simpa [ordinate] using hy

theorem ordinate_test (y z : ℝ) (i j k : Bool) :
    (ordinate y j = ordinate y k ∧ (z = 0 ∨ ordinate y j = -ordinate y i)) ↔
      y = 0 ∨ (j = k ∧ (z = 0 ∨ j = !i)) := by
  by_cases h : y = 0
  · simp [ordinate,h]
  have h₁ : y ≠ -y := by intro e; apply h; linarith
  have h₂ : -y ≠ y := Ne.symm h₁
  cases i <;> cases j <;> cases k <;> simp [ordinate,h,h₁,h₂]

/-- R115. Dokładny test na jednym miejscu, z obiema degeneracjami. -/
theorem regular_at_iff {v y z : ℝ} (hv : 3*v^2 = 1) (hy : y^2+z^2 = 1-v^2)
    (d : Orientations) (x : Box240) :
    regularAt v y z d x ↔ y = 0 ∨
      (d (flipA (parity x).2) = d (flipB (parity x).2) ∧
        (z = 0 ∨ d (flipA (parity x).2) = !d (parity x).2)) := by
  obtain ⟨ax,ay,az⟩ := parity_step x
  obtain ⟨bx,by',bz⟩ := locate240_equivariant x
  simp only [regularAt, signView, ax, ay, az, bx, by', bz, eastPlace, northPlace, upPlace]
  rw [local_regular_iff hv (ordinate_normal hy _) (ordinate_normal hy _)
    (ordinate_normal hy _), ordinate_test]

/-- R115. Dla niezerowych y,z foremność we wszystkich 240 miejscach
jest równoważna naprzemienności w obu kierunkach poprzecznych. -/
theorem regular_iff_checks {v y z : ℝ} (hv : 3*v^2 = 1) (hy : y^2+z^2 = 1-v^2)
    (ny : y ≠ 0) (nz : z ≠ 0) (d : Orientations) :
    (∀ x, regularAt v y z d x) ↔ Checkerboard d := by
  simp only [regular_at_iff hv hy, ny, nz, false_or, checkerboard_iff]
  constructor
  · intro h b
    have e := h (representative false b)
    rw [parity_representative] at e
    exact ⟨e.2,e.1.symm.trans e.2⟩
  · intro h x
    obtain ⟨a,b⟩ := h (parity x).2
    exact ⟨a.trans b.symm,a⟩

/-- R115. Pasy wykluczają foremność w każdym miejscu już przy y ≠ 0. -/
theorem bands_irregular {v y z : ℝ} (hv : 3*v^2 = 1) (hy : y^2+z^2 = 1-v^2)
    (ny : y ≠ 0) {d : Orientations} (hd : Bands d) (x : Box240) :
    ¬ regularAt v y z d x := by
  intro h
  have e := (((regular_at_iff hv hy d x).mp h).resolve_left ny).1
  rcases (bands_iff d).mp hd with k|k <;>
    rw [(k (parity x).2).1,(k (parity x).2).2] at e <;> simp at e

/-- R115. Przy zerowej sumie nie trzeba zakładać z ≠ 0, aby odróżnić
obie klasy. Wystarcza jeden dowolnie wybrany węzeł i y ≠ 0. -/
theorem one_site_test {v y z : ℝ} (hv : 3*v^2 = 1) (hy : y^2+z^2 = 1-v^2)
    (ny : y ≠ 0) {d : Orientations} (hd : degree d = 0) (x : Box240) :
    regularAt v y z d x ↔ Checkerboard d := by
  constructor
  · intro h
    exact ((degree_zero d).mp hd).resolve_right (fun k => bands_irregular hv hy ny k x h)
  · intro h
    obtain ⟨a,b⟩ := (checkerboard_iff d).mp h (parity x).2
    exact (regular_at_iff hv hy d x).mpr (.inr ⟨a.trans b.symm,.inr a⟩)

/-- R115. Dokładnie 16 masek daje same foremne czwórki, a 32 nie dają
ani jednej, w rodzinie 48 przypadków o zerowej sumie i przy y ≠ 0. -/
theorem geometric_split {v y z : ℝ} (hv : 3*v^2 = 1) (hy : y^2+z^2 = 1-v^2)
    (ny : y ≠ 0) :
    Nat.card {p : Choices // degree (drift p.val) = 0 ∧
      ∀ x, regularAt v y z (drift p.val) x} = 16 ∧
    Nat.card {p : Choices // degree (drift p.val) = 0 ∧
      ∀ x, ¬ regularAt v y z (drift p.val) x} = 32 := by
  have a (d : Orientations) :
      (degree d = 0 ∧ ∀ x, regularAt v y z d x) ↔ Checkerboard d :=
    ⟨fun h => (one_site_test hv hy ny h.1 origin).mp (h.2 _),
     fun h => ⟨(degree_zero d).mpr (.inl h),
       fun x => (one_site_test hv hy ny ((degree_zero d).mpr (.inl h)) x).mpr h⟩⟩
  have b (d : Orientations) :
      (degree d = 0 ∧ ∀ x, ¬ regularAt v y z d x) ↔ Bands d :=
    ⟨fun h => ((degree_zero d).mp h.1).resolve_left
      (fun e => h.2 origin ((one_site_test hv hy ny h.1 origin).mpr e)),
     fun h => ⟨(degree_zero d).mpr (.inr h),bands_irregular hv hy ny h⟩⟩
  simp only [a,b]
  exact zero_sum_split.2

end SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs
end

/-! ## Kontrola aksjomatów -/

#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.Connection
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.connection_ext
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gauge
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gauge_comp
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.walkProduct
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.walkProduct_cons
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.walkProduct_append
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.walkProduct_gauge
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.loop_invariant
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treePath
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treePath_isPath
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treePath_self
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treePath_step
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.walkProduct_tree_step
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treeGauge
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treeGauge_root
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.TrivialOnTree
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treeGauge_trivial
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.tree_walk_trivial
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treeGauge_unique
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.fundamentalLoop
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.fundamentalLoop_isCycle
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.holonomy
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.holonomy_gauge
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.reduced_link
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.graph_phase_reduction
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.connected_phase_reduction
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.loop_factorization
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.GaugeEquivalent
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gauge_iff_holonomies
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gauge_iff_loops
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.holonomy_reverse
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.holonomies_realizable
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.fundamental_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.chord_gram
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.overlap
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.overlap_current
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gram_distance
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.edge_live_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.hermitian_self
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.hermitian_scale
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.read_phase
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.same_ray_phase
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.overlap_scale
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.overlap_gauge
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.IsSign
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.real_unit_iff_sign
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.phase_ratio_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.edge_sign_ratio
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.Frame
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.Live
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.ZeroCurrent
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.Prepared
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.frame_iff_zeroCurrent
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.frame_live_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.sign_ratio_trans
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.relative_signs_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.factorAt
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.factorAt_phase
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.factorAt_root
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.all_signs
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.bitSign
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.bitSign_injective
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.bitSign_norm
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.Pinned
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.signedField
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.signedField_injective
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.free_start
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.free_signs
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.prepared_iff_signed
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.prepare
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.initial_bijection
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.freeBits
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.pinned_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.prepared_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.prepared_count_240
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.ConstantOnClasses
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.prepareClasses
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.class_bijection
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.class_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.forward
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.boxGraph
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_forward_adj
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_connected
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.quarter
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.boxLink
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.boxLink_steps
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.boxLink_reverse
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.boxTransport
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_prepared_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.Reference
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.transverse
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.transverse_profile
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.swap_profile
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.transverse_gram
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.vertex
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.vertex_profile
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.hermitian_reverse
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.hermitian_swap
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.vertex_gram
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lastPhase
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lifted
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lastPhase_norm
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lastPhase_step
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lifted_profile
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lifted_overlap
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.reference_amplitudes
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.overlap_reverse
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_angles
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_current_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.edge_live
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lifted_frame
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.full_box_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.positive_example
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lifted_origin
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.full_box_classification
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Axis
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.stepPerm
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.perm_step
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step_comm
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sign
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sign_xor
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Mask
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.origin
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.oddBit
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.parity
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.representative
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.parity_representative
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.PeriodTwo
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.parity_step
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.two_step_reduce
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.period_two_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Choices
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Threads
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Orientations
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.thread
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.readThreads
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.drift
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.stitch
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.stitch_at
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.drift_stitch
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.thread_read
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.stitch_read
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.initial_bijection
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.orientation_read
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.orientation_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.drift_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sign_counts
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.degree
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.checks
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.strips
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.stripes
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Checkerboard
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Bands
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.checkerboard_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.bands_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.degree_zero
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.checkerboard_not_bands
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.pattern_counts
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.zero_sum_split
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Edge
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Face
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Weights
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.nextAxis
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.next_ne
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.axis_order
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step_ne
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.torus_counts
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.boundary
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.four_sides
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.squareCost
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.faceCost
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.mass
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.FaceFloor
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Saturated
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.faceCost_boundary
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.saturated_square
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sum_step
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.square_sum
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.all_faces
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.four_incident_faces
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.fewest_edges
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.floor_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.saturated_mass
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.saturated_axis_mass
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.EdgeSigns
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.switched
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.oddFace
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.squareProduct
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.faceProduct
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.OddFaces
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.squareProduct_eq
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.mask_parity
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.mask_product
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.bareBit
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.bare
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.maskEdge
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.change_mask
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.mask_invariance
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.flipParity
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step_parity
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.bare_odd
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signed_odd
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signed_product
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signed_faces
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.countNeg
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.faceNeg
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.negWeight
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.squareNeg
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.mass_neg
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.faceCost_neg
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.faceNeg_eq
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.one_or_three
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.odd_floor
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.negative_bound
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.negative_eq_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.masked_bound
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.masked_eq_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witnessByte
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witnessMask
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_pinned
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_cell
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_one
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sharp_bound
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.back
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step_back
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.back_step
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step_back_comm
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.BinaryEdges
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.incidence
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.endsAt
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.imbalance
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.Balanced
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.cyclic_imbalance
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.binary_bounds
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.negWeight_binary
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.ends_total
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.perpendicular_zero
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.balanced_incidence_le_one
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.balanced_ends_le_one
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.binary_minimum_unbalanced
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.minimum_unbalanced
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.certified_minimum
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.quarter_balanced
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.link
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.flat_links
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.spinDot
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.exchange
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.spinDot_neg
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_adjoint
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_square
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_isometry
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_exchange
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_anticommute
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.exchange_overlap
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_overlap
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.PositiveReference
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.positive_skew
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.exchange_reverse
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_reverse
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.exchange_skew_overlap
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.cross_skew_overlap
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame_overlap
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signedFrame
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signedFrame_data
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signed_spinDot
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.arbitrary_overlap
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap_negative_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap_product
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.positive_reference_exists
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.negativeOverlaps
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap_minimum
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.SignArray
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame_origin
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.spinDot_self
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame_unit
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame_ne_neg
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.chooseArray
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.readArray
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.arrayEquiv
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.array_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.transverse_alternation
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.transverse_sum
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.longitudinal_sum
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.period_two_count
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.period_two_bound
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_not_period_two
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.periodic_minimum
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.zero_sum_iff_360
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.convention
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.transverse_steps
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame_parity
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.same_frame
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.translate
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.translate_twice
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.translate_pinned
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.same_field
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_iff_masks
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.array_period_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_minima
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_count_128
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.viewWord
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.word_direction
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sqDist
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.word_distance
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.chords
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.local_chords
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.six_lengths
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.equichord
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.local_regular_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.ordinate
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signView
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.regularAt
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.ordinate_normal
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.ordinate_test
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.regular_at_iff
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.regular_iff_checks
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.bands_irregular
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.one_site_test
#print axioms SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.geometric_split
