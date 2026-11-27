import Mathlib

/-!
# Brooks' theorem

**Brooks' theorem** (1941): if every vertex of a finite graph `G` has degree at most `k ≥ 3`
and `G` contains no clique on `k + 1` vertices, then `G` is `k`-colourable. Equivalently,
`χ(G) ≤ Δ(G)` when `Δ(G) ≥ 3` and `G` has no `K_{Δ+1}`.

## Proof

We follow the short proof of Zając (2018), which avoids connectivity arguments. We colour
every vertex set `S` by strong induction on `|S|`.

* If some `v ∈ S` has fewer than `k` neighbours in `S`, colour `S \ {v}` and then `v` greedily.
* Otherwise every `v ∈ S` has all its `k` neighbours in `S`. Pick `v`. Since there is no
  `K_{k+1}`, it has two non-adjacent neighbours `x, y`. Extend the path `x, v, y` to a maximal
  path `p₀, …, p_{r-1}`; all neighbours of its last vertex lie on it.
  * **PATHCOLOR**: along a path whose next vertex is still uncoloured, each vertex has at most
    `k - 1` coloured neighbours, so it can be coloured greedily.
  * **Case 1** (the path covers `S`): give `x` and `y` colour `0`, take a third neighbour
    `p_j` of `v`, colour `p₃ … p_{j-1}` forwards and `p_{r-1} … p_j` backwards by PATHCOLOR,
    and finally `v`, whose neighbours `x, y` share a colour.
  * **Case 2** (the path misses a vertex): the last vertex and its first neighbour `p_j` on the
    path close a cycle `C`. Colour `S \ C` by induction. If no edge leaves `C`, colour `C` by
    induction too. Otherwise let `p_l` be the last vertex of `C` with a neighbour `u` outside.
    Give `p_{l+1}` the colour of `u`, go around the cycle by PATHCOLOR, and finish with `p_l`,
    whose neighbours `u` and `p_{l+1}` share a colour.

## Main results

* `Brooks.colorable`: `∀ v, G.degree v ≤ k`, `3 ≤ k` and `G.CliqueFree (k + 1)` give
  `G.Colorable k`.
* `Brooks.chromaticNumber_le_maxDegree`: `χ(G) ≤ Δ(G)` when `3 ≤ Δ(G)` and
  `G.CliqueFree (Δ(G) + 1)`.

## References

* R. L. Brooks, *On colouring the nodes of a network*, Proc. Cambridge Philos. Soc. 37 (1941),
  194–197.
* M. Zając, *A short proof of Brooks' theorem*, [arXiv:1805.11176](https://arxiv.org/abs/1805.11176).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Brooks

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)

/-- `c` is a proper colouring of `S` with colours `0, …, k - 1`. -/
def Proper (S : Finset V) (c : V → ℕ) : Prop :=
  (∀ v ∈ S, c v < k) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

variable {G k}

lemma proper_empty (c : V → ℕ) : Proper G k ∅ c := ⟨by simp, by simp⟩

/-- Give the new vertex `v` a colour `a` not used by its coloured neighbours. -/
lemma Proper.assign {S : Finset V} {c : V → ℕ} (h : Proper G k S c) {v : V} (hv : v ∉ S) {a : ℕ}
    (ha : a < k) (hfree : ∀ u ∈ S, G.Adj v u → c u ≠ a) :
    Proper G k (insert v S) (Function.update c v a) ∧ ∀ u ∈ S, Function.update c v a u = c u := by
  have hne : ∀ u ∈ S, u ≠ v := fun u hu h => hv (h ▸ hu)
  refine ⟨⟨fun w hw => ?_, fun u hu w hw huw => ?_⟩, fun u hu => by simp [hne u hu]⟩
  · by_cases hwv : w = v
    · subst hwv; simpa using ha
    · simpa [hwv] using h.1 w ((mem_insert.mp hw).resolve_left hwv)
  · by_cases huv : u = v <;> by_cases hwv : w = v
    · subst huv hwv; exact absurd huw (G.loopless.irrefl _)
    · subst huv
      have hw' := (mem_insert.mp hw).resolve_left hwv
      simpa [hwv] using (hfree w hw' huw).symm
    · subst hwv
      have hu' := (mem_insert.mp hu).resolve_left huv
      simpa [huv] using hfree u hu' huw.symm
    · have hu' := (mem_insert.mp hu).resolve_left huv
      have hw' := (mem_insert.mp hw).resolve_left hwv
      simpa [huv, hwv] using h.2 u hu' w hw' huw

/-- If the coloured neighbours of `v` see fewer than `k` colours, `v` can be coloured. -/
lemma Proper.extend {S : Finset V} {c : V → ℕ} (h : Proper G k S c) {v : V} (hv : v ∉ S)
    (hcard : ((G.neighborFinset v ∩ S).image c).card < k) :
    ∃ c', Proper G k (insert v S) c' ∧ ∀ u ∈ S, c' u = c u := by
  obtain ⟨a, ha, han⟩ : ∃ a ∈ range k, a ∉ (G.neighborFinset v ∩ S).image c := by
    by_contra hall
    push Not at hall
    have : range k ⊆ (G.neighborFinset v ∩ S).image c := fun a ha => hall a ha
    have := card_le_card this
    simp at this
    omega
  refine ⟨_, (h.assign hv (mem_range.mp ha) fun u hu huv hc => han ?_)⟩
  exact mem_image.mpr ⟨u, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huv, hu⟩, hc⟩

lemma Proper.extend_of_card {S : Finset V} {c : V → ℕ} (h : Proper G k S c) {v : V} (hv : v ∉ S)
    (hcard : (G.neighborFinset v ∩ S).card < k) :
    ∃ c', Proper G k (insert v S) c' ∧ ∀ u ∈ S, c' u = c u :=
  h.extend hv (card_image_le.trans_lt hcard)

variable (hdeg : ∀ v, G.degree v ≤ k)
include hdeg

/-- If `v` has an uncoloured neighbour, it can be coloured. -/
lemma Proper.extend_of_uncolored {S : Finset V} {c : V → ℕ} (h : Proper G k S c) {v w : V}
    (hv : v ∉ S) (hw : w ∉ S) (hvw : G.Adj v w) :
    ∃ c', Proper G k (insert v S) c' ∧ ∀ u ∈ S, c' u = c u := by
  refine h.extend_of_card hv ?_
  have hsub : G.neighborFinset v ∩ S ⊆ (G.neighborFinset v).erase w := fun u hu => by
    rw [mem_inter] at hu
    exact mem_erase.mpr ⟨fun h' => hw (h' ▸ hu.2), hu.1⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvw), G.card_neighborFinset_eq_degree] at h1
  have := hdeg v
  have : 0 < G.degree v := G.degree_pos_iff_exists_adj v |>.mpr ⟨w, hvw⟩
  omega

/-- If two coloured neighbours of `v` share a colour, `v` can be coloured. -/
lemma Proper.extend_of_twins {S : Finset V} {c : V → ℕ} (h : Proper G k S c) {v x y : V}
    (hv : v ∉ S) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hc : c x = c y) :
    ∃ c', Proper G k (insert v S) c' ∧ ∀ u ∈ S, c' u = c u := by
  refine h.extend hv ?_
  have hyN : y ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvy, hy⟩
  have hxN : x ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvx, hx⟩
  have himg : (G.neighborFinset v ∩ S).image c = ((G.neighborFinset v ∩ S).erase y).image c := by
    ext a
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases huy : u = y
      · exact ⟨x, ⟨fun h' => hxy h', hxN⟩, by rw [huy, hc]⟩
      · exact ⟨u, ⟨huy, hu⟩, rfl⟩
    · rintro ⟨u, ⟨_, hu⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
  rw [himg]
  refine card_image_le.trans_lt ?_
  rw [card_erase_of_mem hyN]
  have h1 := card_le_card (inter_subset_left : G.neighborFinset v ∩ S ⊆ G.neighborFinset v)
  rw [G.card_neighborFinset_eq_degree] at h1
  have := hdeg v
  have : 0 < (G.neighborFinset v ∩ S).card := card_pos.mpr ⟨y, hyN⟩
  omega

/-- **PATHCOLOR**: colour `f 0, …, f (m - 1)` greedily along a path ending at the uncoloured
vertex `f m`. -/
lemma pathColor : ∀ (m : ℕ) (f : ℕ → V) (S : Finset V) (c : V → ℕ), Proper G k S c →
    (∀ i ≤ m, f i ∉ S) → (∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) →
    (∀ i < m, G.Adj (f i) (f (i + 1))) →
    ∃ c', Proper G k (S ∪ (range m).image f) c' ∧ ∀ u ∈ S, c' u = c u := by
  intro m
  induction m with
  | zero => intro f S c h _ _ _; exact ⟨c, by simpa using h, fun _ _ => rfl⟩
  | succ m ih =>
    intro f S c h hS hinj hadj
    obtain ⟨c₁, hc₁, hc₁S⟩ :=
      h.extend_of_uncolored hdeg (hS 0 (by omega)) (hS 1 (by omega)) (hadj 0 (by omega))
    obtain ⟨c₂, hc₂, hc₂S⟩ := ih (fun i => f (i + 1)) (insert (f 0) S) c₁ hc₁
      (fun i hi hmem => by
        rcases mem_insert.mp hmem with h' | h'
        · exact absurd (hinj (i + 1) (by omega) 0 (by omega) h') (by omega)
        · exact hS (i + 1) (by omega) h')
      (fun i hi j hj hij => by have := hinj (i + 1) (by omega) (j + 1) (by omega) hij; omega)
      (fun i hi => hadj (i + 1) (by omega))
    refine ⟨c₂, ?_, fun u hu => (hc₂S u (mem_insert_of_mem hu)).trans (hc₁S u hu)⟩
    convert hc₂ using 1
    ext w
    simp only [mem_union, mem_insert, mem_image, mem_range]
    constructor
    · rintro (hw | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inr hw)
      · rcases i with _ | i
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro ((rfl | hw) | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨0, by omega, rfl⟩
      · exact Or.inl hw
      · exact Or.inr ⟨i + 1, by omega, rfl⟩

omit hdeg

variable (G) in
/-- `p 0, …, p (r - 1)` is a path of distinct vertices of `S`. -/
def IsPathIn (S : Finset V) (r : ℕ) (p : ℕ → V) : Prop :=
  (∀ i < r, p i ∈ S) ∧ (∀ i < r, ∀ j < r, p i = p j → i = j) ∧
    ∀ i, i + 1 < r → G.Adj (p i) (p (i + 1))

lemma IsPathIn.card_le {S : Finset V} {r : ℕ} {p : ℕ → V} (h : IsPathIn G S r p) :
    r ≤ S.card := by
  have hsub : (range r).image p ⊆ S := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact h.1 i (mem_range.mp hi)
  have hinj : Set.InjOn p (range r : Set ℕ) := fun i hi j hj hij =>
    h.2.1 i (mem_range.mp hi) j (mem_range.mp hj) hij
  have := card_le_card hsub
  rwa [card_image_of_injOn hinj, card_range] at this

/-- Every path in `S` extends to a path whose last vertex has all its neighbours on the path
(provided `S` is closed under neighbours). -/
lemma exists_maximal {S : Finset V} (hS : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S) :
    ∀ d r (p : ℕ → V), S.card - r = d → 1 ≤ r → IsPathIn G S r p →
      ∃ r' p', r ≤ r' ∧ (∀ i < r, p' i = p i) ∧ IsPathIn G S r' p' ∧
        ∀ w, G.Adj (p' (r' - 1)) w → ∃ i < r', p' i = w := by
  intro d
  induction d with
  | zero =>
    intro r p hd hr hp
    refine ⟨r, p, le_rfl, fun _ _ => rfl, hp, fun w hw => ?_⟩
    by_contra hnot
    push Not at hnot
    have hp' : IsPathIn G S (r + 1) (fun i => if i = r then w else p i) := by
      refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi => ?_⟩
      · by_cases hir : i = r
        · simp only [hir, if_true]; exact hS _ (hp.1 _ (by omega)) w hw
        · simp only [hir, if_false]; exact hp.1 i (by omega)
      · by_cases hir : i = r <;> by_cases hjr : j = r <;> simp only [hir, hjr, if_true, if_false] at hij
        · omega
        · exact absurd hij.symm (hnot j (by omega))
        · exact absurd hij (hnot i (by omega))
        · exact hp.2.1 i (by omega) j (by omega) hij
      · by_cases hir : i + 1 = r
        · simp only [hir, if_true, show i ≠ r by omega, if_false]
          rw [show i = r - 1 by omega]; exact hw
        · simp only [hir, if_false, show i ≠ r by omega]; exact hp.2.2 i (by omega)
    have := hp'.card_le
    omega
  | succ d ih =>
    intro r p hd hr hp
    by_cases hmax : ∀ w, G.Adj (p (r - 1)) w → ∃ i < r, p i = w
    · exact ⟨r, p, le_rfl, fun _ _ => rfl, hp, hmax⟩
    push Not at hmax
    obtain ⟨w, hw, hnot⟩ := hmax
    have hp' : IsPathIn G S (r + 1) (fun i => if i = r then w else p i) := by
      refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi => ?_⟩
      · by_cases hir : i = r
        · simp only [hir, if_true]; exact hS _ (hp.1 _ (by omega)) w hw
        · simp only [hir, if_false]; exact hp.1 i (by omega)
      · by_cases hir : i = r <;> by_cases hjr : j = r <;> simp only [hir, hjr, if_true, if_false] at hij
        · omega
        · exact absurd hij.symm (hnot j (by omega))
        · exact absurd hij (hnot i (by omega))
        · exact hp.2.1 i (by omega) j (by omega) hij
      · by_cases hir : i + 1 = r
        · simp only [hir, if_true, show i ≠ r by omega, if_false]
          rw [show i = r - 1 by omega]; exact hw
        · simp only [hir, if_false, show i ≠ r by omega]; exact hp.2.2 i (by omega)
    have hcard := hp'.card_le
    obtain ⟨r', p', hrr, hagree, hpath, hmax'⟩ :=
      ih (r + 1) _ (by omega) (by omega) hp'
    refine ⟨r', p', by omega, fun i hi => ?_, hpath, hmax'⟩
    rw [hagree i (by omega)]
    simp [show i ≠ r by omega]

include hdeg in
/-- **Case 1**: the maximal path through `x, v, y` covers all of `S`. -/
lemma case_cover (hk : 3 ≤ k) {S : Finset V} (hS : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S)
    (hdegS : ∀ v ∈ S, G.degree v = k) {r : ℕ} {p : ℕ → V} (hp : IsPathIn G S r p) (hr : 3 ≤ r)
    (hrS : r = S.card) (hxy : ¬ G.Adj (p 0) (p 2)) : ∃ c, Proper G k S c := by
  have hpinj : ∀ a < r, ∀ b < r, p a = p b ↔ a = b :=
    fun a ha b hb => ⟨hp.2.1 a ha b hb, fun h => h ▸ rfl⟩
  have hall : ∀ w ∈ S, ∃ i < r, p i = w := by
    have hsub : (range r).image p ⊆ S := fun w hw => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      exact hp.1 i (mem_range.mp hi)
    have hinj : Set.InjOn p (range r : Set ℕ) := fun i hi j hj hij =>
      hp.2.1 i (mem_range.mp hi) j (mem_range.mp hj) hij
    have heq : (range r).image p = S := eq_of_subset_of_card_le hsub (by
      rw [card_image_of_injOn hinj, card_range, hrS])
    intro w hw
    rw [← heq] at hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact ⟨i, mem_range.mp hi, rfl⟩
  have hv : p 1 ∈ S := hp.1 1 (by omega)
  -- a third neighbour `z` of `v = p 1`
  obtain ⟨z, hz, hz0, hz2⟩ : ∃ z, G.Adj (p 1) z ∧ z ≠ p 0 ∧ z ≠ p 2 := by
    have hcard : 0 < (((G.neighborFinset (p 1)).erase (p 0)).erase (p 2)).card := by
      have h1 := pred_card_le_card_erase (s := (G.neighborFinset (p 1)).erase (p 0)) (a := p 2)
      have h2 := pred_card_le_card_erase (s := G.neighborFinset (p 1)) (a := p 0)
      rw [G.card_neighborFinset_eq_degree, hdegS _ hv] at h2
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hcard
    simp only [mem_erase, SimpleGraph.mem_neighborFinset] at hz
    exact ⟨z, hz.2.2, hz.2.1, hz.1⟩
  obtain ⟨j, hj, rfl⟩ := hall z (hS _ hv z hz)
  have hj3 : 3 ≤ j := by
    have h0 : j ≠ 0 := fun h => hz0 (by rw [h])
    have h2 : j ≠ 2 := fun h => hz2 (by rw [h])
    have h1 : j ≠ 1 := fun h => G.loopless.irrefl _ (by rw [h] at hz; exact hz)
    omega
  have hadj : ∀ i, i + 1 < r → G.Adj (p i) (p (i + 1)) := hp.2.2
  -- Step A: colour `x = p 0` and `y = p 2` with colour `0`
  have hA : Proper G k {p 0, p 2} (fun _ => 0) := by
    refine ⟨fun _ _ => show 0 < k by omega, fun u hu w hw huw => ?_⟩
    simp only [mem_insert, mem_singleton] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd huw (G.loopless.irrefl _)
    · exact absurd huw hxy
    · exact absurd huw.symm hxy
    · exact absurd huw (G.loopless.irrefl _)
  -- Step B: colour `p 3, …, p (j - 1)` along the path towards `p j`
  obtain ⟨c₂, hc₂, hc₂A⟩ := pathColor hdeg (j - 3) (fun i => p (3 + i)) {p 0, p 2} _ hA
    (fun i hi hmem => by
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · have := (hpinj _ (by omega) _ (by omega)).mp h; omega
      · have := (hpinj _ (by omega) _ (by omega)).mp h; omega)
    (fun i hi i' hi' h => by have := (hpinj _ (by omega) _ (by omega)).mp h; omega)
    (fun i hi => by simpa [add_assoc] using hadj (3 + i) (by omega))
  -- Step C: colour `p (r - 1), …, p j` backwards along the path towards `v = p 1`
  set S₁ := ({p 0, p 2} : Finset V) ∪ (range (j - 3)).image (fun i => p (3 + i)) with hS₁
  set f : ℕ → V := fun i => if i < r - j then p (r - 1 - i) else p 1 with hf
  have hmemS₁ : ∀ w ∈ S₁, ∃ a, (a = 0 ∨ a = 2 ∨ (3 ≤ a ∧ a < j)) ∧ p a = w := by
    intro w hw
    simp only [hS₁, mem_union, mem_insert, mem_singleton, mem_image, mem_range] at hw
    rcases hw with (rfl | rfl) | ⟨t, ht, rfl⟩
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3 + t, by omega, rfl⟩
  have hfidx : ∀ i ≤ r - j, ∃ a < r,
      ((i < r - j ∧ a = r - 1 - i) ∨ (i = r - j ∧ a = 1)) ∧ f i = p a := by
    intro i hi
    by_cases h : i < r - j
    · exact ⟨r - 1 - i, by omega, Or.inl ⟨h, rfl⟩, by simp [hf, h]⟩
    · exact ⟨1, by omega, Or.inr ⟨by omega, rfl⟩, by simp [hf, h]⟩
  obtain ⟨c₃, hc₃, hc₃B⟩ := pathColor hdeg (r - j) f S₁ c₂ hc₂
    (fun i hi hmem => by
      obtain ⟨a, ha, hacase, hfa⟩ := hfidx i hi
      obtain ⟨b, hb, hbw⟩ := hmemS₁ _ hmem
      rw [hfa] at hbw
      have := (hpinj b (by omega) a ha).mp hbw
      omega)
    (fun i hi i' hi' h => by
      obtain ⟨a, ha, hacase, hfa⟩ := hfidx i hi
      obtain ⟨a', ha', hacase', hfa'⟩ := hfidx i' hi'
      rw [hfa, hfa'] at h
      have := (hpinj a ha a' ha').mp h
      rcases hacase with h3 | h3 <;> rcases hacase' with h4 | h4 <;> omega)
    (fun i hi => by
      by_cases h : i + 1 < r - j
      · simp only [hf, h, show i < r - j by omega, if_true]
        have := hadj (r - 1 - (i + 1)) (by omega)
        rw [show r - 1 - (i + 1) + 1 = r - 1 - i by omega] at this
        exact this.symm
      · simp only [hf, show i < r - j by omega, h, if_true, if_false]
        rw [show r - 1 - i = j by omega]
        exact hz.symm)
  -- Step D: colour `v = p 1`; its neighbours `x` and `y` share colour `0`
  set S₂ := S₁ ∪ (range (r - j)).image f with hS₂
  have hx₂ : p 0 ∈ S₂ := mem_union_left _ (mem_union_left _ (by simp))
  have hy₂ : p 2 ∈ S₂ := mem_union_left _ (mem_union_left _ (by simp))
  have hv₂ : p 1 ∉ S₂ := by
    intro hmem
    rcases mem_union.mp hmem with hmem | hmem
    · obtain ⟨b, hb, hbw⟩ := hmemS₁ _ hmem
      have := (hpinj b (by omega) 1 (by omega)).mp hbw
      omega
    · obtain ⟨t, ht, hft⟩ := mem_image.mp hmem
      obtain ⟨a, ha, hacase, hfa⟩ := hfidx t (by have := mem_range.mp ht; omega)
      rw [hfa] at hft
      have := (hpinj a ha 1 (by omega)).mp hft
      have := mem_range.mp ht
      rcases hacase with h3 | h3 <;> omega
  have hc₃x : c₃ (p 0) = 0 := by
    rw [hc₃B _ (mem_union_left _ (by simp)), hc₂A _ (by simp)]
  have hc₃y : c₃ (p 2) = 0 := by
    rw [hc₃B _ (mem_union_left _ (by simp)), hc₂A _ (by simp)]
  have hx0 : p 0 ≠ p 2 := fun h => by have := (hpinj 0 (by omega) 2 (by omega)).mp h; omega
  obtain ⟨c₄, hc₄, -⟩ := hc₃.extend_of_twins hdeg hv₂ hx₂ hy₂ hx0 (hadj 0 (by omega)).symm
    (hadj 1 (by omega)) (by rw [hc₃x, hc₃y])
  refine ⟨c₄, ?_⟩
  convert hc₄ using 1
  ext w
  constructor
  · intro hw
    obtain ⟨i, hi, rfl⟩ := hall w hw
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i < j) ∨ (j ≤ i ∧ i < r)) with
      rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_insert_of_mem hx₂
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem hy₂
    · refine mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨i - 3, mem_range.mpr (by omega), by congr 1; omega⟩)))
    · refine mem_insert_of_mem (mem_union_right _ (mem_image.mpr
        ⟨r - 1 - i, mem_range.mpr (by omega), ?_⟩))
      simp only [hf, show r - 1 - i < r - j by omega, if_true]
      congr 1; omega
  · intro hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hv
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨b, hb, rfl⟩ := hmemS₁ _ hw
      exact hp.1 b (by omega)
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
      obtain ⟨a, ha, -, hfa⟩ := hfidx t (by have := mem_range.mp ht; omega)
      rw [hfa]; exact hp.1 a ha

include hdeg in
/-- **Case 2**: the maximal path through `x, v, y` misses a vertex of `S`. Its last vertex closes a
cycle `C`; colour `S \ C` by induction and then go around the cycle. -/
lemma case_cycle {S : Finset V} {r : ℕ} {p : ℕ → V} (hp : IsPathIn G S r p)
    (hr : 3 ≤ r) (hrS : r < S.card) (hmax : ∀ w, G.Adj (p (r - 1)) w → ∃ i < r, p i = w)
    (IH : ∀ T : Finset V, T.card < S.card → ∃ c, Proper G k T c) : ∃ c, Proper G k S c := by
  classical
  have hpinj : ∀ a < r, ∀ b < r, p a = p b ↔ a = b :=
    fun a ha b hb => ⟨hp.2.1 a ha b hb, fun h => h ▸ rfl⟩
  have hadj : ∀ i, i + 1 < r → G.Adj (p i) (p (i + 1)) := hp.2.2
  -- the first neighbour `p j` of the last vertex `p (r - 1)`
  have hex : ∃ i, G.Adj (p i) (p (r - 1)) :=
    ⟨r - 2, by have := hadj (r - 2) (by omega); rwa [show r - 2 + 1 = r - 1 by omega] at this⟩
  set j := Nat.find hex with hj_def
  have hj : G.Adj (p j) (p (r - 1)) := Nat.find_spec hex
  have hjmin : ∀ i < j, ¬ G.Adj (p i) (p (r - 1)) := fun i hi => Nat.find_min hex hi
  have hjle : j ≤ r - 2 := Nat.find_min' hex
    (by have := hadj (r - 2) (by omega); rwa [show r - 2 + 1 = r - 1 by omega] at this)
  -- the cycle `C = p j, …, p (r - 1)` and the rest `S'`
  set C := (Ico j r).image p with hC
  have hmemC : ∀ w, w ∈ C ↔ ∃ i, j ≤ i ∧ i < r ∧ p i = w := by
    intro w; simp [hC, mem_Ico, and_assoc]
  have hCS : C ⊆ S := fun w hw => by
    obtain ⟨i, -, hi, rfl⟩ := (hmemC w).mp hw
    exact hp.1 i hi
  set S' := S \ C with hS'
  have hS'card : S'.card < S.card := by
    refine card_lt_card ((ssubset_iff_of_subset sdiff_subset).mpr ⟨p (r - 1), hp.1 _ (by omega), ?_⟩)
    rw [mem_sdiff, not_and, not_not]
    exact fun _ => (hmemC _).mpr ⟨r - 1, by omega, by omega, rfl⟩
  obtain ⟨c', hc'⟩ := IH S' hS'card
  by_cases hedge : ∃ i, j ≤ i ∧ i < r ∧ ∃ u ∈ S', G.Adj (p i) u
  swap
  · -- no edge between `C` and `S'`: colour both by induction
    push Not at hedge
    have hCcard : C.card < S.card := by
      have h1 : C.card ≤ (Ico j r).card := card_image_le
      rw [Nat.card_Ico] at h1
      omega
    obtain ⟨c'', hc''⟩ := IH C hCcard
    refine ⟨fun w => if w ∈ C then c'' w else c' w, fun w hw => ?_, fun u hu w hw huw => ?_⟩
    · by_cases hwC : w ∈ C
      · simp only [hwC, if_true]; exact hc''.1 w hwC
      · simp only [hwC, if_false]; exact hc'.1 w (mem_sdiff.mpr ⟨hw, hwC⟩)
    · by_cases huC : u ∈ C <;> by_cases hwC : w ∈ C <;> simp only [huC, hwC, if_true, if_false]
      · exact hc''.2 u huC w hwC huw
      · obtain ⟨i, hi1, hi2, rfl⟩ := (hmemC u).mp huC
        exact absurd huw (hedge i hi1 hi2 w (mem_sdiff.mpr ⟨hw, hwC⟩))
      · obtain ⟨i, hi1, hi2, rfl⟩ := (hmemC w).mp hwC
        exact absurd huw.symm (hedge i hi1 hi2 u (mem_sdiff.mpr ⟨hu, huC⟩))
      · exact hc'.2 u (mem_sdiff.mpr ⟨hu, huC⟩) w (mem_sdiff.mpr ⟨hw, hwC⟩) huw
  -- the last vertex `p l` of `C` with a neighbour `u` outside `C`
  set I := (Ico j r).filter (fun i => ∃ u ∈ S', G.Adj (p i) u) with hI
  have hIne : I.Nonempty := by
    obtain ⟨i, hi1, hi2, hu⟩ := hedge
    exact ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hi1, hi2⟩, hu⟩⟩
  set l := I.max' hIne with hl_def
  have hlI : l ∈ I := I.max'_mem hIne
  rw [hI, mem_filter, mem_Ico] at hlI
  obtain ⟨⟨hjl, hlr⟩, u, huS', hlu⟩ := hlI
  have hlmax : ∀ i, j ≤ i → i < r → (∃ w ∈ S', G.Adj (p i) w) → i ≤ l := fun i h1 h2 h3 =>
    I.le_max' i (mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, h2⟩, h3⟩)
  have hS'C : ∀ w ∈ S', w ∉ C := fun w hw => (mem_sdiff.mp hw).2
  have hlr' : l + 1 < r := by
    by_contra hcon
    have hl : l = r - 1 := by omega
    rw [hl] at hlu
    obtain ⟨i, hi, rfl⟩ := hmax u hlu
    have hij : j ≤ i := by
      by_contra h'
      exact hjmin i (by omega) hlu.symm
    exact hS'C _ huS' ((hmemC _).mpr ⟨i, hij, hi, rfl⟩)
  have hnext : ∀ w ∈ S', ¬ G.Adj (p (l + 1)) w := fun w hw h' => by
    have := hlmax (l + 1) (by omega) hlr' ⟨w, hw, h'⟩
    omega
  have hpC : ∀ i, j ≤ i → i < r → p i ∉ S' := fun i h1 h2 h' =>
    hS'C _ h' ((hmemC _).mpr ⟨i, h1, h2, rfl⟩)
  -- Step A: give `p (l + 1)` the colour of `u`
  obtain ⟨hc₁, hc₁S'⟩ := hc'.assign (hpC (l + 1) (by omega) hlr') (hc'.1 u huS')
    (fun w hw h' => absurd h' (hnext w hw))
  set c₁ := Function.update c' (p (l + 1)) (c' u) with hc₁_def
  -- going around the cycle, starting after `p (l + 1)`
  set m := r - j with hm
  set idx : ℕ → ℕ := fun t => if l + 1 + t < r then l + 1 + t else l + 1 + t - m with hidx
  have hidx_cases : ∀ t, (l + 1 + t < r ∧ idx t = l + 1 + t) ∨
      (r ≤ l + 1 + t ∧ idx t = l + 1 + t - m) := by
    intro t
    by_cases h : l + 1 + t < r
    · exact Or.inl ⟨h, by simp [hidx, h]⟩
    · exact Or.inr ⟨by omega, by simp [hidx, h]⟩
  set S₁ := insert (p (l + 1)) S' with hS₁
  have hnotS₁ : ∀ t, 1 ≤ t → t < m → p (idx t) ∉ S₁ := by
    intro t h1 h2 hmem
    rcases mem_insert.mp hmem with h | h
    · have := (hpinj _ (by rcases hidx_cases t with h' | h' <;> omega) _ hlr').mp h
      rcases hidx_cases t with h' | h' <;> omega
    · exact hpC (idx t) (by rcases hidx_cases t with h' | h' <;> omega)
        (by rcases hidx_cases t with h' | h' <;> omega) h
  -- Step B: colour around the cycle up to (but excluding) `p l`
  obtain ⟨c₂, hc₂, hc₂S₁⟩ := pathColor hdeg (m - 2) (fun i => p (idx (i + 1))) S₁ c₁ hc₁
    (fun i hi => hnotS₁ (i + 1) (by omega) (by omega))
    (fun i hi i' hi' h => by
      have := (hpinj _ (by rcases hidx_cases (i + 1) with h' | h' <;> omega) _
        (by rcases hidx_cases (i' + 1) with h' | h' <;> omega)).mp h
      rcases hidx_cases (i + 1) with h1 | h1 <;> rcases hidx_cases (i' + 1) with h2 | h2 <;> omega)
    (fun i hi => by
      rcases hidx_cases (i + 1) with h1 | h1 <;> rcases hidx_cases (i + 1 + 1) with h2 | h2
      · rw [h1.2, h2.2]; exact hadj _ (by omega)
      · rw [h1.2, h2.2, show l + 1 + (i + 1 + 1) - m = j by omega,
          show l + 1 + (i + 1) = r - 1 by omega]
        exact hj.symm
      · omega
      · rw [h1.2, h2.2, show l + 1 + (i + 1 + 1) - m = l + 1 + (i + 1) - m + 1 by omega]
        exact hadj _ (by omega))
  -- Step C: colour `p l`; its neighbours `u` and `p (l + 1)` share a colour
  set S₂ := S₁ ∪ (range (m - 2)).image (fun i => p (idx (i + 1))) with hS₂
  have hu₂ : u ∈ S₂ := mem_union_left _ (mem_insert_of_mem huS')
  have hl1₂ : p (l + 1) ∈ S₂ := mem_union_left _ (mem_insert_self _ _)
  have hl₂ : p l ∉ S₂ := by
    intro hmem
    rcases mem_union.mp hmem with hmem | hmem
    · rcases mem_insert.mp hmem with h | h
      · have := (hpinj _ (by omega) _ hlr').mp h; omega
      · exact hpC l hjl hlr h
    · obtain ⟨t, ht, h⟩ := mem_image.mp hmem
      have ht := mem_range.mp ht
      have := (hpinj _ (by rcases hidx_cases (t + 1) with h' | h' <;> omega) _ hlr).mp h
      rcases hidx_cases (t + 1) with h' | h' <;> omega
  have hune : u ≠ p (l + 1) := fun h => hpC (l + 1) (by omega) hlr' (h ▸ huS')
  have hcu : c₂ u = c₂ (p (l + 1)) := by
    rw [hc₂S₁ _ (mem_insert_of_mem huS'), hc₂S₁ _ (mem_insert_self _ _), hc₁_def,
      Function.update_self, Function.update_of_ne hune]
  obtain ⟨c₃, hc₃, -⟩ := hc₂.extend_of_twins hdeg hl₂ hu₂ hl1₂ hune hlu (hadj l hlr') hcu
  refine ⟨c₃, ?_⟩
  convert hc₃ using 1
  ext w
  constructor
  · intro hw
    by_cases hwC : w ∈ C
    · obtain ⟨i, hi1, hi2, rfl⟩ := (hmemC w).mp hwC
      rcases (by omega : i = l ∨ i = l + 1 ∨ l + 1 < i ∨ i < l) with rfl | rfl | h | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem hl1₂
      · refine mem_insert_of_mem (mem_union_right _ (mem_image.mpr
          ⟨i - (l + 1) - 1, mem_range.mpr (by omega), ?_⟩))
        rcases hidx_cases (i - (l + 1) - 1 + 1) with h' | h'
        · rw [h'.2]; congr 1; omega
        · omega
      · refine mem_insert_of_mem (mem_union_right _ (mem_image.mpr
          ⟨i + m - (l + 1) - 1, mem_range.mpr (by omega), ?_⟩))
        rcases hidx_cases (i + m - (l + 1) - 1 + 1) with h' | h'
        · omega
        · rw [h'.2]; congr 1; omega
    · exact mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hw, hwC⟩)))
  · intro hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hp.1 l hlr
    rcases mem_union.mp hw with hw | hw
    · rcases mem_insert.mp hw with rfl | hw
      · exact hp.1 _ hlr'
      · exact (mem_sdiff.mp hw).1
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
      have ht := mem_range.mp ht
      exact hp.1 _ (by rcases hidx_cases (t + 1) with h' | h' <;> omega)

include hdeg in
/-- Every vertex set has a proper `k`-colouring (strong induction on its size). -/
lemma exists_proper (hk : 3 ≤ k) (hfree : G.CliqueFree (k + 1)) (S : Finset V) :
    ∃ c, Proper G k S c := by
  suffices h : ∀ n, ∀ S : Finset V, S.card = n → ∃ c, Proper G k S c from h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro S hSn
  have IH' : ∀ T : Finset V, T.card < S.card → ∃ c, Proper G k T c :=
    fun T hT => IH T.card (hSn ▸ hT) T rfl
  -- a vertex with fewer than `k` neighbours in `S` is coloured last
  by_cases hlow : ∃ v ∈ S, (G.neighborFinset v ∩ S).card < k
  · obtain ⟨v, hv, hlt⟩ := hlow
    obtain ⟨c, hc⟩ := IH' (S.erase v) (card_erase_lt_of_mem hv)
    obtain ⟨c', hc', -⟩ := hc.extend_of_card (notMem_erase v S)
      ((card_le_card (inter_subset_inter_left (erase_subset v S))).trans_lt hlt)
    rw [insert_erase hv] at hc'
    exact ⟨c', hc'⟩
  push Not at hlow
  -- otherwise every vertex of `S` has all its `k` neighbours in `S`
  have hNS : ∀ v ∈ S, G.neighborFinset v ∩ S = G.neighborFinset v := fun v hv =>
    eq_of_subset_of_card_le inter_subset_left (by
      rw [G.card_neighborFinset_eq_degree]; exact (hdeg v).trans (hlow v hv))
  have hclosed : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S := fun v hv w hw => by
    have : w ∈ G.neighborFinset v ∩ S := by
      rw [hNS v hv]; exact (G.mem_neighborFinset _ _).mpr hw
    exact (mem_inter.mp this).2
  have hdegS : ∀ v ∈ S, G.degree v = k := fun v hv =>
    le_antisymm (hdeg v) (by rw [← G.card_neighborFinset_eq_degree, ← hNS v hv]; exact hlow v hv)
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨fun _ => 0, proper_empty _⟩
  -- two non-adjacent neighbours `x, y` of `v` (otherwise `K_{k+1}`)
  obtain ⟨x, hx, y, hy, hxy, hnxy⟩ : ∃ x ∈ G.neighborFinset v, ∃ y ∈ G.neighborFinset v,
      x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hcon
    push Not at hcon
    apply hfree (insert v (G.neighborFinset v))
    refine ⟨?_, ?_⟩
    · rw [coe_insert]
      exact SimpleGraph.IsClique.insert (fun a ha b hb hab => hcon a ha b hb hab)
        (fun b hb _ => (G.mem_neighborFinset _ _).mp hb)
    · rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, hdegS v hv]
  rw [SimpleGraph.mem_neighborFinset] at hx hy
  have hxv : x ≠ v := hx.ne.symm
  have hyv : y ≠ v := hy.ne.symm
  -- the path `x, v, y`, extended to a maximal path
  have hp0 : IsPathIn G S 3 (fun i => if i = 0 then x else if i = 1 then v else y) := by
    refine ⟨fun i hi => ?_, fun i hi j hj h => ?_, fun i hi => ?_⟩
    · interval_cases i
      · exact hclosed v hv x hx
      · exact hv
      · exact hclosed v hv y hy
    · interval_cases i <;> interval_cases j <;> simp_all
    · have hi' : i < 2 := by omega
      interval_cases i
      · exact hx.symm
      · exact hy
  obtain ⟨r, p, hr3, hagree, hpath, hmaxp⟩ := exists_maximal hclosed _ 3 _ rfl (by omega) hp0
  have hp0x : p 0 = x := by rw [hagree 0 (by omega)]; simp
  have hp2y : p 2 = y := by rw [hagree 2 (by omega)]; simp
  rcases eq_or_lt_of_le hpath.card_le with hrS | hrS
  · exact case_cover hdeg hk hclosed hdegS hpath hr3 hrS (by rw [hp0x, hp2y]; exact hnxy)
  · exact case_cycle hdeg hpath hr3 hrS hmaxp IH'

include hdeg in
/-- **Brooks' theorem.** A finite graph with maximum degree at most `k ≥ 3` and no clique on
`k + 1` vertices is `k`-colourable. -/
theorem colorable (hk : 3 ≤ k) (hfree : G.CliqueFree (k + 1)) : G.Colorable k := by
  obtain ⟨c, hc⟩ := exists_proper hdeg hk hfree univ
  exact ⟨SimpleGraph.Coloring.mk (fun v => (⟨c v, hc.1 v (mem_univ v)⟩ : Fin k))
    fun {u v} huv h => hc.2 u (mem_univ u) v (mem_univ v) huv (congrArg Fin.val h)⟩

omit hdeg

/-- **Brooks' theorem**, in terms of the maximum degree `Δ`: if `Δ ≥ 3` and there is no clique on
`Δ + 1` vertices, then `χ(G) ≤ Δ`. -/
theorem chromaticNumber_le_maxDegree (h3 : 3 ≤ G.maxDegree)
    (hfree : G.CliqueFree (G.maxDegree + 1)) : G.chromaticNumber ≤ G.maxDegree :=
  (colorable (G.degree_le_maxDegree) h3 hfree).chromaticNumber_le

end Brooks
