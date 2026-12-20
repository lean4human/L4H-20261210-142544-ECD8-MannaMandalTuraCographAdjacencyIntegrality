import Target
import CographAlgebra
import D5.S3.Combinatorics.Graph.Cographs.CographSeinsche

namespace MannaMandalTuraCographAdjacencyIntegrality
open Matrix Polynomial

abbrev Cotree.LeafIndex {V : Type} : Cotree V → Type
  | .leaf _ => Unit
  | .union l r => l.LeafIndex ⊕ r.LeafIndex
  | .join l r => l.LeafIndex ⊕ r.LeafIndex

instance Cotree.leafFintype {V : Type} : (T : Cotree V) → Fintype T.LeafIndex
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .union l r =>
    letI := leafFintype l
    letI := leafFintype r
    inferInstanceAs (Fintype (l.LeafIndex ⊕ r.LeafIndex))
  | .join l r =>
    letI := leafFintype l
    letI := leafFintype r
    inferInstanceAs (Fintype (l.LeafIndex ⊕ r.LeafIndex))

instance Cotree.leafDecidableEq {V : Type} : (T : Cotree V) → DecidableEq T.LeafIndex
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .union l r =>
    letI := leafDecidableEq l
    letI := leafDecidableEq r
    inferInstanceAs (DecidableEq (l.LeafIndex ⊕ r.LeafIndex))
  | .join l r =>
    letI := leafDecidableEq l
    letI := leafDecidableEq r
    inferInstanceAs (DecidableEq (l.LeafIndex ⊕ r.LeafIndex))

noncomputable def Cotree.leafMatrix {V : Type} : (T : Cotree V) →
    Matrix T.LeafIndex T.LeafIndex ℤ
  | .leaf _ => 0
  | .union l r => Cograph.block l.leafMatrix r.leafMatrix 0
  | .join l r => Cograph.block l.leafMatrix r.leafMatrix 1

theorem Cograph.shift_zero {V : Type} (A : Matrix V V ℤ) : Cograph.shift A 0 = A := by
  ext i j
  simp [Cograph.shift]

theorem Cotree.characteristic_pair {V : Type} (T : Cotree V) :
    T.polynomials.1 = T.leafMatrix.charpoly ∧
    T.polynomials.2 = T.leafMatrix.charpoly - (Cograph.shift T.leafMatrix 1).charpoly := by
  induction T with
  | leaf v =>
    change (X : ℤ[X]) = (0 : Matrix Unit Unit ℤ).charpoly ∧
      (1 : ℤ[X]) = (0 : Matrix Unit Unit ℤ).charpoly -
        (Cograph.shift (0 : Matrix Unit Unit ℤ) 1).charpoly
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charpoly, Matrix.det_unique]
    simp [Cograph.shift, Matrix.charmatrix_apply_eq]
  | union l r il ir =>
    simp only [Cotree.polynomials, Cotree.leafMatrix]
    rw [il.1, il.2, ir.1, ir.2]
    have hz := Cograph.block_charpoly l.leafMatrix r.leafMatrix 0 0
    have ho := Cograph.block_charpoly l.leafMatrix r.leafMatrix 0 1
    simp only [Cograph.shift_zero, C_0, C_1, zero_pow (by decide : 2 ≠ 0), zero_mul,
      sub_zero, add_zero, mul_zero, one_mul] at hz ho
    change _ = (Cograph.block l.leafMatrix r.leafMatrix 0).charpoly ∧ _ =
      (Cograph.block l.leafMatrix r.leafMatrix 0).charpoly -
        (Cograph.shift (Cograph.block l.leafMatrix r.leafMatrix 0) 1).charpoly
    rw [hz, ho, sub_sub_cancel]
    exact ⟨rfl, rfl⟩
  | join l r il ir =>
    simp only [Cotree.polynomials, Cotree.leafMatrix]
    rw [il.1, il.2, ir.1, ir.2]
    have hz := Cograph.block_charpoly l.leafMatrix r.leafMatrix 1 0
    have ho := Cograph.block_charpoly l.leafMatrix r.leafMatrix 1 1
    simp only [Cograph.shift_zero, C_0, C_1, one_pow, one_mul, mul_one, zero_mul, sub_zero] at hz ho
    change _ = (Cograph.block l.leafMatrix r.leafMatrix 1).charpoly ∧ _ =
      (Cograph.block l.leafMatrix r.leafMatrix 1).charpoly -
        (Cograph.shift (Cograph.block l.leafMatrix r.leafMatrix 1) 1).charpoly
    rw [hz, ho, sub_sub_cancel]
    exact ⟨rfl, rfl⟩



end MannaMandalTuraCographAdjacencyIntegrality

namespace MannaMandalTuraCographAdjacencyIntegrality

open Matrix Polynomial Classical

def Cotree.label {V : Type} : (T : Cotree V) → T.LeafIndex → V
  | .leaf v => fun _ => v
  | .union l r => Sum.elim l.label r.label
  | .join l r => Sum.elim l.label r.label

theorem Cotree.mem_leaves_iff {V : Type} (T : Cotree V) (v : V) :
    v ∈ T.leaves ↔ ∃ i, T.label i = v := by
  induction T with
  | leaf w => simp [Cotree.leaves, Cotree.label, eq_comm]
  | union l r hl hr =>
    simp [Cotree.leaves, Cotree.label, Sum.exists, hl, hr]
  | join l r hl hr =>
    simp [Cotree.leaves, Cotree.label, Sum.exists, hl, hr]

theorem Cotree.label_mem {V : Type} (T : Cotree V) (i : T.LeafIndex) :
    T.label i ∈ T.leaves := (T.mem_leaves_iff _).2 ⟨i, rfl⟩

theorem Cotree.adj_mem {V : Type} (T : Cotree V) {u v : V} (h : T.adj u v) :
    u ∈ T.leaves ∧ v ∈ T.leaves := by
  induction T with
  | leaf w => exact h.elim
  | union l r hl hr =>
    rcases h with h | h
    · obtain ⟨hu, hv⟩ := hl h
      exact ⟨List.mem_append_left _ hu, List.mem_append_left _ hv⟩
    · obtain ⟨hu, hv⟩ := hr h
      exact ⟨List.mem_append_right _ hu, List.mem_append_right _ hv⟩
  | join l r hl hr =>
    rcases h with h | h | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain ⟨hu, hv⟩ := hl h
      exact ⟨List.mem_append_left _ hu, List.mem_append_left _ hv⟩
    · obtain ⟨hu, hv⟩ := hr h
      exact ⟨List.mem_append_right _ hu, List.mem_append_right _ hv⟩
    · exact ⟨List.mem_append_left _ hu, List.mem_append_right _ hv⟩
    · exact ⟨List.mem_append_right _ hu, List.mem_append_left _ hv⟩

theorem cotree_label_sum_injective {V : Type} (l r : Cotree V)
    (hl : Function.Injective l.label) (hr : Function.Injective r.label)
    (hd : l.leaves.Disjoint r.leaves) :
    Function.Injective (Sum.elim l.label r.label) := by
  intro x y h
  rcases x with i | i <;> rcases y with j | j
  · exact congrArg Sum.inl (hl h)
  · change l.label i = r.label j at h
    exact False.elim (List.disjoint_left.mp hd (l.label_mem i) (h.symm ▸ r.label_mem j))
  · change r.label i = l.label j at h
    exact False.elim (List.disjoint_left.mp hd (l.label_mem j) (h ▸ r.label_mem i))
  · exact congrArg Sum.inr (hr h)

theorem Cotree.label_injective {V : Type} (T : Cotree V) (h : T.leaves.Nodup) :
    Function.Injective T.label := by
  induction T with
  | leaf v => exact fun a b _ => Subsingleton.elim a b
  | union l r il ir =>
    obtain ⟨hl, hr, hd⟩ := List.nodup_append'.mp h
    exact cotree_label_sum_injective l r (il hl) (ir hr) hd
  | join l r il ir =>
    obtain ⟨hl, hr, hd⟩ := List.nodup_append'.mp h
    exact cotree_label_sum_injective l r (il hl) (ir hr) hd

theorem cotree_absence_of_cross_membership {V : Type} {l r : Cotree V}
    (hd : l.leaves.Disjoint r.leaves) :
    (∀ i, l.label i ∉ r.leaves) ∧ (∀ j, r.label j ∉ l.leaves) :=
  ⟨fun i h => List.disjoint_left.mp hd (l.label_mem i) h,
   fun j h => List.disjoint_left.mp hd h (r.label_mem j)⟩

theorem Cotree.matrix_eq_ite_adj {V : Type} (T : Cotree V) (h : T.leaves.Nodup)
    (i j : T.LeafIndex) : T.leafMatrix i j = if T.adj (T.label i) (T.label j) then 1 else 0 := by
  induction T with
  | leaf v => simp [Cotree.leafMatrix, Cotree.adj]
  | union l r il ir =>
    obtain ⟨hl, hr, hd⟩ := List.nodup_append'.mp h
    obtain ⟨hR, hL⟩ := cotree_absence_of_cross_membership hd
    rcases i with i | i <;> rcases j with j | j
    · have hOther : ¬ r.adj (l.label i) (l.label j) := fun e => hR _ (r.adj_mem e).1
      simp [Cotree.leafMatrix, Cograph.block, Cotree.adj, Cotree.label, hOther, il hl]
    · have hLeft : ¬ l.adj (l.label i) (r.label j) := fun e => hL _ (l.adj_mem e).2
      have hRight : ¬ r.adj (l.label i) (r.label j) := fun e => hR _ (r.adj_mem e).1
      simp [Cotree.leafMatrix, Cograph.block, Cotree.adj, Cotree.label, hLeft, hRight]
    · have hLeft : ¬ l.adj (r.label i) (l.label j) := fun e => hL _ (l.adj_mem e).1
      have hRight : ¬ r.adj (r.label i) (l.label j) := fun e => hR _ (r.adj_mem e).2
      simp [Cotree.leafMatrix, Cograph.block, Cotree.adj, Cotree.label, hLeft, hRight]
    · have hOther : ¬ l.adj (r.label i) (r.label j) := fun e => hL _ (l.adj_mem e).1
      simp [Cotree.leafMatrix, Cograph.block, Cotree.adj, Cotree.label, hOther, ir hr]
  | join l r il ir =>
    obtain ⟨hl, hr, hd⟩ := List.nodup_append'.mp h
    obtain ⟨hR, hL⟩ := cotree_absence_of_cross_membership hd
    rcases i with i | i <;> rcases j with j | j
    · have hOther : ¬ r.adj (l.label i) (l.label j) := fun e => hR _ (r.adj_mem e).1
      simp [Cotree.leafMatrix, Cograph.block, Cotree.adj, Cotree.label, hOther, hR, il hl]
    · simp [Cotree.leafMatrix, Cograph.block, Cotree.adj, Cotree.label, l.label_mem, r.label_mem]
    · simp [Cotree.leafMatrix, Cograph.block, Cotree.adj, Cotree.label, l.label_mem, r.label_mem]
    · have hOther : ¬ l.adj (r.label i) (r.label j) := fun e => hL _ (l.adj_mem e).1
      simp [Cotree.leafMatrix, Cograph.block, Cotree.adj, Cotree.label, hOther, hL, ir hr]



end MannaMandalTuraCographAdjacencyIntegrality

namespace MannaMandalTuraCographAdjacencyIntegrality

open Matrix Polynomial

theorem Cotree.polynomials_adjacency_charpoly {n : ℕ} {G : SimpleGraph (Fin n)}
    (T : Cotree (Fin n)) (hT : T.represents G) :
    T.polynomials.1.map (Int.castRingHom ℝ) = (adjacencyMatrix G).charpoly := by
  classical
  obtain ⟨hn, hc, ha⟩ := hT
  let e : T.LeafIndex ≃ Fin n := Equiv.ofBijective T.label
    ⟨T.label_injective hn, fun v => (T.mem_leaves_iff v).mp (hc v)⟩
  rw [(T.characteristic_pair).1, ← Matrix.charpoly_map, ← Matrix.charpoly_reindex e]
  congr 1
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, T.matrix_eq_ite_adj hn]
  have hi : T.label (e.symm i) = i := e.apply_symm_apply i
  have hj : T.label (e.symm j) = j := e.apply_symm_apply j
  rw [hi, hj, ← ha i j]
  by_cases h : G.Adj i j <;> simp [adjacencyMatrix, h]

theorem Cotree.adjacency_certificate {n : ℕ} {G : SimpleGraph (Fin n)}
    (T : Cotree (Fin n)) (hT : T.represents G) :
    adjacencyIntegral G ↔ T.polynomials.1 ∣ integerRootBoundPolynomial n := by
  classical
  have hA : (adjacencyMatrix G).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    simp [adjacencyMatrix, G.adj_comm]
  have hdiag (i : Fin n) : adjacencyMatrix G i i = 0 := by
    simp [adjacencyMatrix]
  have hentries (i j : Fin n) : |adjacencyMatrix G i j| ≤ 1 := by
    by_cases h : G.Adj i j <;> simp [adjacencyMatrix, h]
  exact cograph_certificate_iff hA hdiag hentries (T.polynomials_adjacency_charpoly hT)



end MannaMandalTuraCographAdjacencyIntegrality

namespace MannaMandalTuraCographAdjacencyIntegrality

theorem component_split {V : Type} [DecidableEq V] (s : Finset V)
    (H : SimpleGraph (↑s : Type)) (h : ¬H.Preconnected) :
    ∃ l r : Finset V,
      l.Nonempty ∧ r.Nonempty ∧ l ∪ r = s ∧ Disjoint l r ∧
      ∀ (u : ↑s) (v : ↑s), u.val ∈ l → v.val ∈ r → ¬H.Adj u v := by
  classical
  simp only [SimpleGraph.Preconnected, not_forall] at h
  obtain ⟨u, v, huv⟩ := h
  let l := s.filter fun x => ∃ hx : x ∈ s, H.Reachable u ⟨x, hx⟩
  let r := s \ l
  have hl : l ⊆ s := Finset.filter_subset _ _
  have hl_mem (x : ↑s) : x.val ∈ l ↔ H.Reachable u x := by
    rcases x with ⟨x, hx⟩
    simp [l, hx]
  have hr_mem (x : ↑s) : x.val ∈ r ↔ ¬H.Reachable u x := by
    simp [r, x.property, hl_mem]
  refine ⟨l, r, ⟨u, (hl_mem u).mpr .rfl⟩, ⟨v, (hr_mem v).mpr huv⟩, ?_, ?_, ?_⟩
  · exact Finset.union_sdiff_of_subset hl
  · exact Finset.disjoint_sdiff
  · intro x y hx hy hxy
    exact (hr_mem y).mp hy (((hl_mem x).mp hx).trans hxy.reachable)

theorem cotree_partition {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (hp : G.IsP4Free) (s : Finset V) (hs : 1 < s.card) :
    ∃ (l r : Finset V) (join : Bool),
      l.Nonempty ∧ r.Nonempty ∧ l ∪ r = s ∧ Disjoint l r ∧
      ∀ u ∈ l, ∀ v ∈ r, G.Adj u v ↔ join = true := by
  classical
  have : Nontrivial (↑s : Type) := Fintype.one_lt_card_iff_nontrivial.mp (by
    simpa only [Fintype.card_coe] using hs)
  let H := G.induce (s : Set V)
  have hpH : H.IsP4Free := hp.induce _
  rcases hpH.not_preconnected_or_compl with hl | hr
  · obtain ⟨l,r,hln,hrn,hu,hd,hcross⟩ := component_split s H hl
    refine ⟨l,r,false,hln,hrn,hu,hd,?_⟩
    intro u hu' v hv'
    have hu'' : u ∈ s := hu ▸ Finset.mem_union_left r hu'
    have hv'' : v ∈ s := hu ▸ Finset.mem_union_right l hv'
    simpa [H, SimpleGraph.induce_adj] using hcross ⟨u, hu''⟩ ⟨v, hv''⟩ hu' hv'
  · obtain ⟨l,r,hln,hrn,hu,hd,hcross⟩ := component_split s Hᶜ hr
    refine ⟨l,r,true,hln,hrn,hu,hd,?_⟩
    intro u hu' v hv'
    have hu'' : u ∈ s := hu ▸ Finset.mem_union_left r hu'
    have hv'' : v ∈ s := hu ▸ Finset.mem_union_right l hv'
    have hne : (⟨u, hu''⟩ : ↑s) ≠ ⟨v, hv''⟩ := by
      intro h
      have he : u = v := congrArg Subtype.val h
      exact Finset.disjoint_left.mp hd hu' (he.symm ▸ hv')
    have hn := hcross ⟨u, hu''⟩ ⟨v, hv''⟩ hu' hv'
    rw [H.compl_adj] at hn
    simpa [H, SimpleGraph.induce_adj, hne] using hn

end MannaMandalTuraCographAdjacencyIntegrality

namespace MannaMandalTuraCographAdjacencyIntegrality

def Cotree.onFinset {V : Type} (T : Cotree V) (G : SimpleGraph V)
    (s : Finset V) : Prop :=
  T.leaves.Nodup ∧ (∀ v, v ∈ T.leaves ↔ v ∈ s) ∧
    ∀ u ∈ s, ∀ v ∈ s, G.Adj u v ↔ T.adj u v

theorem cotree_assemble {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {l r : Finset V} {L R : Cotree V} {join : Bool}
    (hL : L.onFinset G l) (hR : R.onFinset G r) (hd : Disjoint l r)
    (hcross : ∀ u ∈ l, ∀ v ∈ r, G.Adj u v ↔ join = true) :
    (if join then Cotree.join L R else Cotree.union L R).onFinset G (l ∪ r) := by
  classical
  obtain ⟨hLn, hLm, hLa⟩ := hL
  obtain ⟨hRn, hRm, hRa⟩ := hR
  have hdisj : L.leaves.Disjoint R.leaves :=
    List.disjoint_left.mpr fun _ ha hb =>
      Finset.disjoint_left.mp hd ((hLm _).mp ha) ((hRm _).mp hb)
  have hnodup : (L.leaves ++ R.leaves).Nodup := List.nodup_append'.mpr ⟨hLn, hRn, hdisj⟩
  have hmem (x : V) : x ∈ L.leaves ++ R.leaves ↔ x ∈ l ∪ r := by
    simp only [List.mem_append, Finset.mem_union, hLm, hRm]
  have hl (x : V) (hx : x ∈ l) : x ∉ R.leaves :=
    fun hx' => Finset.disjoint_left.mp hd hx ((hRm _).mp hx')
  have hr (x : V) (hx : x ∈ r) : x ∉ L.leaves :=
    fun hx' => Finset.disjoint_left.mp hd ((hLm _).mp hx') hx
  have hcase (u v : V) (hu : u ∈ l ∪ r) (hv : v ∈ l ∪ r) :
      G.Adj u v ↔ (if join then Cotree.join L R else Cotree.union L R).adj u v := by
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · have hRight : ¬R.adj u v := fun ha => hl u hu (R.adj_mem ha).1
      cases join <;> simp [Cotree.adj, hLa u hu v hv, hRight, hl u hu, hl v hv]
    · have hLeft : ¬L.adj u v := fun ha => hr v hv (L.adj_mem ha).2
      have hRight : ¬R.adj u v := fun ha => hl u hu (R.adj_mem ha).1
      rw [hcross u hu v hv]
      cases join <;> simp [Cotree.adj, hLeft, hRight, (hLm u).mpr hu, (hRm v).mpr hv]
    · have hLeft : ¬L.adj u v := fun ha => hr u hu (L.adj_mem ha).1
      have hRight : ¬R.adj u v := fun ha => hl v hv (R.adj_mem ha).2
      rw [G.adj_comm, hcross v hv u hu]
      cases join <;> simp [Cotree.adj, hLeft, hRight, (hRm u).mpr hu, (hLm v).mpr hv]
    · have hLeft : ¬L.adj u v := fun ha => hr u hu (L.adj_mem ha).1
      cases join <;> simp [Cotree.adj, hRa u hu v hv, hLeft, hr u hu, hr v hv]
  refine ⟨?_, ?_, fun u hu v hv => hcase u v hu hv⟩
  · cases join <;> exact hnodup
  · intro x
    cases join <;> exact hmem x

theorem cotree_of_nonempty_finset {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hp : G.IsP4Free) (s : Finset V) (hs : s.Nonempty) :
    ∃ T : Cotree V, T.onFinset G s := by
  classical
  by_cases hcard : 1 < s.card
  · obtain ⟨l, r, join, hl, hr, hs', hd, hcross⟩ := cotree_partition G hp s hcard
    have hlt : l.card < s.card := by
      rw [← hs', Finset.card_union_of_disjoint hd]
      exact Nat.lt_add_of_pos_right hr.card_pos
    have hrt : r.card < s.card := by
      rw [← hs', Finset.card_union_of_disjoint hd]
      exact Nat.lt_add_of_pos_left hl.card_pos
    obtain ⟨L, hL⟩ := cotree_of_nonempty_finset hp l hl
    obtain ⟨R, hR⟩ := cotree_of_nonempty_finset hp r hr
    exact ⟨_, hs' ▸ cotree_assemble hL hR hd hcross⟩
  · have h : s.card = 1 := by
      have := hs.card_pos
      omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨Cotree.leaf v, by simp [Cotree.onFinset, Cotree.leaves, Cotree.adj]⟩
termination_by s.card

theorem cotree_represents_of_no_path {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 0 < n) (h : IsEmpty (SimpleGraph.Embedding (SimpleGraph.pathGraph 4) G)) :
    ∃ T : Cotree (Fin n), T.represents G := by
  have hp : G.IsP4Free :=
    SimpleGraph.isP4Free_iff_not_pathGraph_four_isIndContained.mpr
      (fun he => h.false he.some)
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨T, hN, hm, ha⟩ := cotree_of_nonempty_finset hp Finset.univ hs
  exact ⟨T, hN, fun v => (hm v).mpr (Finset.mem_univ v),
    fun u v => ha u (Finset.mem_univ u) v (Finset.mem_univ v)⟩

end MannaMandalTuraCographAdjacencyIntegrality
