import Mathlib

open Matrix

theorem cotree_rank_two_recurrence {R : Type*} [CommRing R]
    (p₁ p₂ q₁ q₂ r₁ r₂ c t : R) (hr₁ : p₁ * r₁ = q₁) (hr₂ : p₂ * r₂ = q₂) :
    (p₁ * p₂) *
      (1 - !![t, c + t; c + t, t] * Matrix.diagonal ![r₁, r₂]).det =
      (p₁ * p₂ - c ^ 2 * q₁ * q₂) -
        t * (q₁ * p₂ + p₁ * q₂ + 2 * c * q₁ * q₂) := by
  rw [← hr₁, ← hr₂]
  simp [Matrix.det_fin_two, Matrix.vecMul_diagonal]
  ring

open Matrix

theorem cotree_shifted_determinant {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    (D : Matrix V V R) (U : Matrix V (Fin 2) R) (hD : IsUnit D.det)
    (p₁ p₂ q₁ q₂ r₁ r₂ c t : R) (hp : D.det = p₁ * p₂)
    (hr₁ : p₁ * r₁ = q₁) (hr₂ : p₂ * r₂ = q₂)
    (hblock : Uᵀ * (D⁻¹ * U) = Matrix.diagonal ![r₁, r₂]) :
    (D - U * (!![t, c + t; c + t, t] * Uᵀ)).det =
      (p₁ * p₂ - c ^ 2 * q₁ * q₂) -
        t * (q₁ * p₂ + p₁ * q₂ + 2 * c * q₁ * q₂) := by
  have hdet := Matrix.det_add_mul U (-(!![t, c + t; c + t, t] * Uᵀ)) hD
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg, Matrix.mul_assoc] at hdet
  rw [hdet, ← Matrix.mul_assoc Uᵀ, Matrix.mul_assoc Uᵀ, hblock, hp]
  exact cotree_rank_two_recurrence p₁ p₂ q₁ q₂ r₁ r₂ c t hr₁ hr₂

open Matrix
open scoped BigOperators

theorem cotree_child_block_formula {R V W : Type*} [CommRing R]
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (A : Matrix V V R) (B : Matrix W W R) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (c t : R) :
    let p₁ := A.det
    let p₂ := B.det
    let q₁ := p₁ * ∑ i : V, ∑ j : V, A⁻¹ i j
    let q₂ := p₂ * ∑ i : W, ∑ j : W, B⁻¹ i j
    (Matrix.fromBlocks
      (A - Matrix.of (fun _ _ => t)) (Matrix.of (fun _ _ => -(c + t)))
      (Matrix.of (fun _ _ => -(c + t))) (B - Matrix.of (fun _ _ => t))).det =
      (p₁ * p₂ - c ^ 2 * q₁ * q₂) -
        t * (q₁ * p₂ + p₁ * q₂ + 2 * c * q₁ * q₂) := by
  classical
  dsimp only
  let D := Matrix.fromBlocks A (0 : Matrix V W R) (0 : Matrix W V R) B
  let Dinv := Matrix.fromBlocks A⁻¹ (0 : Matrix V W R) (0 : Matrix W V R) B⁻¹
  let U : Matrix (V ⊕ W) (Fin 2) R := Matrix.of fun i => Sum.elim (fun _ => ![1, 0])
    (fun _ => ![0, 1]) i
  let r₁ := ∑ i : V, ∑ j : V, A⁻¹ i j
  let r₂ := ∑ i : W, ∑ j : W, B⁻¹ i j
  have hd : D.det = A.det * B.det := Matrix.det_fromBlocks_zero₂₁ _ _ _
  have hD : IsUnit D.det := hd ▸ hA.mul hB
  have hDi : D * Dinv = 1 := by
    dsimp only [D, Dinv]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv _ hA, Matrix.mul_nonsing_inv _ hB, Matrix.fromBlocks_one]
  have hinv : D⁻¹ = Dinv := by
    calc
      D⁻¹ = D⁻¹ * 1 := by rw [Matrix.mul_one]
      _ = D⁻¹ * (D * Dinv) := by rw [hDi]
      _ = Dinv := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD, Matrix.one_mul]
  have hblock : Uᵀ * (D⁻¹ * U) = Matrix.diagonal ![r₁, r₂] := by
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Dinv, r₁, r₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal,
        Matrix.transpose_apply]
  have hshift : D - U * (!![t, c + t; c + t, t] * Uᵀ) =
      Matrix.fromBlocks
        (A - Matrix.of (fun _ _ => t)) (Matrix.of (fun _ _ => -(c + t)))
        (Matrix.of (fun _ _ => -(c + t))) (B - Matrix.of (fun _ _ => t)) := by
    ext (i | i) (j | j) <;>
      simp [D, U, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
  rw [← hshift]
  exact cotree_shifted_determinant D U hD A.det B.det (A.det * r₁) (B.det * r₂)
    r₁ r₂ c t hd rfl rfl hblock

open Matrix
open scoped BigOperators

theorem determinant_sub_all_ones {R V : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] (A : Matrix V V R) (hA : IsUnit A.det) (t : R) :
    (A - Matrix.of (fun _ _ => t)).det =
      A.det - t * (A.det * ∑ i : V, ∑ j : V, A⁻¹ i j) := by
  let u : Matrix V Unit R := Matrix.replicateCol Unit (fun _ => 1)
  let v : Matrix Unit V R := Matrix.replicateRow Unit (fun _ => t)
  have huv : u * v = Matrix.of (fun _ _ => t) := by ext; simp [u, v, Matrix.mul_apply]
  have hdet := Matrix.det_add_mul u (-v) hA
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg, huv] at hdet
  rw [hdet]
  have hsmall : (1 - v * A⁻¹ * u).det = 1 - t * ∑ i : V, ∑ j : V, A⁻¹ i j := by
    rw [Matrix.det_unique]
    simp [u, v, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsmall]
  ring

open Matrix Polynomial
open scoped BigOperators

noncomputable def Cograph.shift {V : Type*} (A : Matrix V V ℤ) (t : ℤ) : Matrix V V ℤ :=
  A + Matrix.of (fun _ _ => t)

noncomputable def Cograph.block {V W : Type*} (A : Matrix V V ℤ) (B : Matrix W W ℤ)
    (c : ℤ) : Matrix (V ⊕ W) (V ⊕ W) ℤ :=
  Matrix.fromBlocks A (Matrix.of (fun _ _ => c)) (Matrix.of (fun _ _ => c)) B

theorem Cograph.charmatrix_shift {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (t : ℤ) :
    (Cograph.shift A t).charmatrix = A.charmatrix - Matrix.of (fun _ _ => C t) := by
  ext i j
  simp only [Matrix.charmatrix_apply, Cograph.shift, Matrix.sub_apply, Matrix.add_apply,
    Matrix.of_apply, map_add]
  abel_nf

theorem Cograph.block_shift {V W : Type*} (A : Matrix V V ℤ) (B : Matrix W W ℤ)
    (c t : ℤ) : Cograph.shift (Cograph.block A B c) t =
      Cograph.block (Cograph.shift A t) (Cograph.shift B t) (c + t) := by
  ext (i | i) (j | j) <;> simp [Cograph.shift, Cograph.block]

theorem Cograph.shifted_charpoly_map {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (t : ℤ) :
    let φ := algebraMap ℤ[X] (FractionRing ℤ[X])
    let M := A.charmatrix.map φ
    φ (Cograph.shift A t).charpoly =
      (M - Matrix.of (fun _ _ => φ (C t))).det := by
  dsimp only
  rw [Matrix.charpoly, RingHom.map_det, Cograph.charmatrix_shift]
  congr 1
  ext i j
  simp

theorem Cograph.block_charpoly {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (A : Matrix V V ℤ) (B : Matrix W W ℤ) (c t : ℤ) :
    let p₁ := A.charpoly
    let p₂ := B.charpoly
    let q₁ := p₁ - (Cograph.shift A 1).charpoly
    let q₂ := p₂ - (Cograph.shift B 1).charpoly
    (Cograph.shift (Cograph.block A B c) t).charpoly =
      (p₁ * p₂ - C c ^ 2 * q₁ * q₂) -
        C t * (q₁ * p₂ + p₁ * q₂ + 2 * C c * q₁ * q₂) := by
  dsimp only
  let K := FractionRing ℤ[X]
  let φ : ℤ[X] →+* K := algebraMap ℤ[X] K
  let A' := A.charmatrix.map φ
  let B' := B.charmatrix.map φ
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hAd : A'.det = φ A.charpoly := (RingHom.map_det φ _).symm
  have hBd : B'.det = φ B.charpoly := (RingHom.map_det φ _).symm
  have hA : IsUnit A'.det := isUnit_iff_ne_zero.mpr (by
    rw [hAd]
    exact fun h => A.charpoly_monic.ne_zero (hinj (h.trans (map_zero φ).symm)))
  have hB : IsUnit B'.det := isUnit_iff_ne_zero.mpr (by
    rw [hBd]
    exact fun h => B.charpoly_monic.ne_zero (hinj (h.trans (map_zero φ).symm)))
  have hAq : A'.det * (∑ i : V, ∑ j : V, A'⁻¹ i j) =
      φ (A.charpoly - (Cograph.shift A 1).charpoly) := by
    rw [map_sub, Cograph.shifted_charpoly_map]
    simp only [map_one]
    change _ = φ A.charpoly - (A' - Matrix.of (fun _ _ => (1 : K))).det
    rw [determinant_sub_all_ones A' hA, ← hAd, one_mul, sub_sub_cancel]
  have hBq : B'.det * (∑ i : W, ∑ j : W, B'⁻¹ i j) =
      φ (B.charpoly - (Cograph.shift B 1).charpoly) := by
    rw [map_sub, Cograph.shifted_charpoly_map]
    simp only [map_one]
    change _ = φ B.charpoly - (B' - Matrix.of (fun _ _ => (1 : K))).det
    rw [determinant_sub_all_ones B' hB, ← hBd, one_mul, sub_sub_cancel]
  apply hinj
  rw [Cograph.block_shift, Matrix.charpoly, RingHom.map_det]
  unfold Cograph.block
  rw [Matrix.charmatrix_fromBlocks, Cograph.charmatrix_shift, Cograph.charmatrix_shift]
  simp only [RingHom.mapMatrix_apply]
  have hmap : (Matrix.fromBlocks
      (A.charmatrix - Matrix.of (fun _ _ => C t))
      (-(Matrix.of (fun _ _ => c + t) : Matrix V W ℤ).map C)
      (-(Matrix.of (fun _ _ => c + t) : Matrix W V ℤ).map C)
      (B.charmatrix - Matrix.of (fun _ _ => C t))).map φ =
    Matrix.fromBlocks
      (A' - Matrix.of (fun _ _ => φ (C t)))
      (Matrix.of (fun _ _ => -(φ (C c) + φ (C t))))
      (Matrix.of (fun _ _ => -(φ (C c) + φ (C t))))
      (B' - Matrix.of (fun _ _ => φ (C t))) := by
    ext (i | i) (j | j) <;> simp [A', B', map_add, neg_add, add_comm]
  rw [hmap]
  rw [cotree_child_block_formula A' B' hA hB, hAq, hBq, hAd, hBd]
  have htwo : φ (2 : ℤ[X]) = 2 := map_natCast φ 2
  simp [htwo]

open scoped BigOperators

theorem adjacency_eigenvalue_abs_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, A i i = 0) (hentries : ∀ i j, |A i j| ≤ 1)
    {lam : ℝ} {v : Fin n → ℝ} (hv : v ≠ 0)
    (heigen : A.mulVec v = lam • v) :
    |lam| ≤ (n : ℝ) - 1 := by
  classical
  have hcoord : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨k, hk⟩ := hcoord
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
    ⟨k, Finset.mem_univ k⟩
  have hi_pos : 0 < |v i| :=
    (abs_pos.mpr hk).trans_le (hi k (Finset.mem_univ k))
  have heq : ∑ j, A i j * v j = lam * v i := congrFun heigen i
  have hsum : ∑ j, A i j * v j = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag i, zero_mul, add_zero]
  have hcount : ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (Nat.one_le_of_lt i.isLt))
  apply le_of_mul_le_mul_right _ hi_pos
  calc
    |lam| * |v i| = |∑ j ∈ Finset.univ.erase i, A i j * v j| := by
      rw [← abs_mul, ← heq, hsum]
    _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, |v i| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      calc
        |A i j| * |v j| ≤ 1 * |v j| :=
          mul_le_mul_of_nonneg_right (hentries i j) (abs_nonneg _)
        _ ≤ |v i| := by simpa only [one_mul] using hi j (Finset.mem_univ j)
    _ = ((n : ℝ) - 1) * |v i| := by rw [Finset.sum_const, nsmul_eq_mul, hcount]

open Polynomial
open scoped BigOperators

noncomputable def cographRootProduct (n : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1), (X - C k)

theorem cographRootProduct_dvd {n : ℕ} {k : Fin n → ℤ}
    (hk : ∀ i, k i ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)) :
    (∏ i, (X - C (k i))) ∣ cographRootProduct n ^ n := by
  classical
  calc
    (∏ i, (X - C (k i))) ∣ (∏ _i : Fin n, cographRootProduct n) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
        Finset.dvd_prod_of_mem (fun j : ℤ => X - C j) (hk i)
    _ = cographRootProduct n ^ n := by simp

theorem cographRootProduct_root {n : ℕ} {p : ℤ[X]}
    (hd : p ∣ cographRootProduct n ^ n) {x : ℝ}
    (hx : p.eval₂ (Int.castRingHom ℝ) x = 0) :
    ∃ k : ℤ, x = (k : ℝ) := by
  obtain ⟨w, hw⟩ := hd
  have he : (cographRootProduct n ^ n).eval₂ (Int.castRingHom ℝ) x = 0 := by
    rw [hw, eval₂_mul, hx, zero_mul]
  rw [eval₂_pow] at he
  have hp := ((pow_eq_zero_iff').mp he).1
  simp only [cographRootProduct, eval₂_finsetProd, eval₂_sub, eval₂_X, eval₂_C] at hp
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨k, sub_eq_zero.mp hk⟩




theorem cograph_certificate_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0) (hentries : ∀ i j, |A i j| ≤ 1)
    {p : ℤ[X]} (hp : p.map (Int.castRingHom ℝ) = A.charpoly) :
    (∀ x : ℝ, (∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = x • v) →
      ∃ k : ℤ, x = (k : ℝ)) ↔ p ∣ cographRootProduct n ^ n := by
  classical
  constructor
  · intro hintegral
    have hvec (i : Fin n) : ⇑(hA.eigenvectorBasis i) ≠ 0 := by
      intro hzero
      exact hA.eigenvectorBasis.toBasis.ne_zero i ((WithLp.ofLp_injective 2) hzero)
    choose k hk using (fun i : Fin n =>
      hintegral (hA.eigenvalues i) ⟨⇑(hA.eigenvectorBasis i), hvec i,
        hA.mulVec_eigenvectorBasis i⟩)
    have hkBound (i : Fin n) : k i ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1) := by
      have hb := adjacency_eigenvalue_abs_bound hdiag hentries (hvec i)
        (hA.mulVec_eigenvectorBasis i)
      have hb' := abs_le.mp (hk i ▸ hb)
      rw [Finset.mem_Icc]
      constructor
      · exact_mod_cast hb'.1
      · exact_mod_cast hb'.2
    have hprod : p = ∏ i, (X - C (k i)) := by
      apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
      rw [hp, hA.charpoly_eq, Polynomial.map_prod]
      simp [Polynomial.map_sub, hk]
    rw [hprod]
    exact cographRootProduct_dvd hkBound
  · rintro h x ⟨v, hv, he⟩
    have hvec : Module.End.HasEigenvector A.mulVecLin x v :=
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
    have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
      (Module.End.hasEigenvalue_of_hasEigenvector hvec)
    rw [Matrix.charpoly_mulVecLin, ← hp] at hroot
    exact cographRootProduct_root h (by simpa only [IsRoot, eval_map] using hroot)
