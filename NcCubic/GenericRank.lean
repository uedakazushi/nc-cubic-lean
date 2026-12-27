/- Generic full block rank, with an explicit open on the cubic, including m=0. -/
module
public import NcCubic.BlockRank
public import NcCubic.CubicLocus
public import NcCubic.GradientIndependence
public import NcCubic.BlockHessian

@[expose] public noncomputable section
namespace NcCubic.BlockRank
open MvPolynomial Module LinearMap Matrix CubicLocus
open scoped Classical
variable {N k m : ℕ}

abbrev Poly (k m : ℕ) := MvPolynomial (BlockIndex k m) ℂ
abbrev Potentials (k m : ℕ) := Fin k → MvPolynomial (Fin 3 ⊕ Fin m) ℂ

def part (f : Potentials k m) (s : Fin k) : Poly k m := rename (blockVariable s) (f s)
def grad (F : Poly k m) (x : Space k m) (s : Fin k) : Triple :=
  fun i => eval x (pderiv (.inl (s,i)) F)

/-- All first partials, even after a change of coordinates, are nonzero. -/
theorem basis_partials_ne {F : CubicPolynomial N} (hF : F.IsHomogeneous 3)
    (hiso : HasIsolatedGradientZero F) (b : Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (j : BlockIndex k m) : pderiv j (polynomialInBasis F b) ≠ 0 := by
  intro h
  rw [← polynomialInBasis_directionalDerivative] at h
  have hz : directionalDerivative (b j) F = 0 :=
    (polynomialBasisEquiv b).injective (h.trans (map_zero (polynomialBasisEquiv b)).symm)
  exact b.ne_zero j (GradientIndependence.constant_syzygy_zero hF hiso (b j) hz)

theorem basis_prime {F : CubicPolynomial N} (hN : 3 ≤ N) (hF : F.IsHomogeneous 3)
    (hiso : HasIsolatedGradientZero F) (b : Basis (BlockIndex k m) ℂ (CoordinateSpace N)) :
    Prime (polynomialInBasis F b) :=
  (MulEquiv.prime_iff (polynomialBasisEquiv b)).mpr (prime_cubic (by simpa) hF hiso)

variable {F : Poly k m} {f : Potentials k m}

theorem grad_eq (hsum : F = ∑ s, part f s) (x : Space k m) (s : Fin k) (i : Fin 3) :
    grad F x s i = eval x (pderiv (.inl (s,i)) (part f s)) := by
  simp only [grad, hsum, part, pderiv_block_sum]

/-- In the centre-free case a nonzero block value separates the Euler line.
The identity remains valid for a singular plane cubic. -/
theorem block_euler_zero_center {F : Poly k 0} {f : Potentials k 0}
    (hf : ∀ s, (f s).IsHomogeneous 3) (hsum : F = ∑ s, part f s)
    (x : Space k 0) (s : Fin k) :
    grad F x s ⬝ᵥ block x s = 3 * eval x (part f s) := by
  have hh : (part f s).IsHomogeneous 3 := (hf s).rename_isHomogeneous
  have h := congrArg (eval x) hh.sum_X_mul_pderiv
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single s] at h
  · rw [dotProduct_comm]
    simpa [dotProduct, block, grad_eq hsum, nsmul_eq_mul] using h
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro i _
    rw [show pderiv (Sum.inl (t,i)) (part f s) = 0 from
      JacobianBlocks.block_independent t s ht i (f s), mul_zero]
  · simp

/-- A block is not proportional to the whole cubic: differentiate in
a different block. Nonzero partials also rule out the zero multiple. -/
theorem not_dvd_part (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hn : ∀ j, pderiv j F ≠ 0) (s t : Fin k) (ht : t ≠ s) :
    ¬ F ∣ part f s := by
  have hnz : part f s ≠ 0 := by
    intro hz
    apply hn (.inl (s,0))
    rw [hsum]
    exact (pderiv_block_sum f s 0).trans (by change pderiv _ (part f s) = _; rw [hz, map_zero])
  rintro ⟨a, ha⟩
  have ha0 := right_ne_zero_of_mul (ha ▸ hnz : F * a ≠ 0)
  have hd := (show (part f s).IsHomogeneous 3 from (hf s).rename_isHomogeneous).totalDegree hnz
  rw [ha, totalDegree_mul_of_isDomain hp.ne_zero ha0, hF.totalDegree hp.ne_zero] at hd
  have hac := totalDegree_eq_zero_iff_eq_C.mp (show a.totalDegree = 0 by omega)
  have hdif : pderiv (.inl (t,0)) (part f s) = 0 :=
    JacobianBlocks.block_independent t s ht 0 (f s)
  rw [ha, pderiv_mul, show pderiv (Sum.inl (t,0)) a = 0 from by rw [hac, pderiv_C],
    mul_zero, add_zero] at hdif
  exact (mul_ne_zero (hn _) ha0) hdif

/-- One homogeneous equation whose nonvanishing excludes the Euler line,
uniformly in both the ambient space and on the hypersurface. -/
theorem euler_separator (hN : 5 ≤ 3*k+m) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hn : ∀ j, pderiv j F ≠ 0) :
    ∃ (d : ℕ) (D : Poly k m), D.IsHomogeneous d ∧ ¬ F ∣ D ∧
      ∀ x, eval x D ≠ 0 → x ∉ (sharp m (grad F x)).range := by
  by_cases hm : m = 0
  · subst m
    let s : Fin k := ⟨0, by omega⟩
    let t : Fin k := ⟨1, by omega⟩
    refine ⟨3, part f s, (hf s).rename_isHomogeneous,
      not_dvd_part hf hsum hF hp hn s t (by simp [s,t]), ?_⟩
    intro x hx he
    have h := ((mem_sharp_range (grad F x) x).mp he).2 s
    have hz : grad F x s ⬝ᵥ block x s = 0 := by
      split at h
      · rw [h, dotProduct_zero]
      · exact h
    rw [block_euler_zero_center hf hsum] at hz
    exact mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) hx hz
  · let u : Fin m := ⟨0, by omega⟩
    refine ⟨1, X (.inr u), isHomogeneous_X _ _, ?_, ?_⟩
    · intro h
      have he := totalDegree_le_of_dvd_of_isDomain h (X_ne_zero _)
      rw [totalDegree_X, hF.totalDegree hp.ne_zero] at he
      omega
    · intro x hx he
      exact hx ((eval_X _).trans (((mem_sharp_range _ x).mp he).1 u))

/-- On the full block rank locus, the Euler direction lying
outside the image is an open condition. -/
def RegularAt (F : Poly k m) (x : Space k m) : Prop :=
  (∀ s, grad F x s ≠ 0) ∧ x ∉ (sharp m (grad F x)).range

theorem generic_regular (hN : 5 ≤ 3*k+m) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hn : ∀ j, pderiv j F ≠ 0) :
    Generically 0 (RegularAt F) ∧ Generically F (RegularAt F) := by
  obtain ⟨d,D,hD,hnd,he⟩ := euler_separator hN hf hsum hF hp hn
  let g : Fin k → Poly k m := fun s => pderiv (.inl (s,0)) F
  have hg (s : Fin k) : (g s).IsHomogeneous 2 := by
    simpa only [g] using (hF.pderiv (i := Sum.inl (s,0)))
  have hprod : ¬ F ∣ ∏ s, g s := by
    rw [hp.dvd_finsetProd_iff]
    rintro ⟨s,_,hs⟩
    have h := totalDegree_le_of_dvd_of_isDomain hs (hn _)
    rw [hF.totalDegree hp.ne_zero] at h
    exact (by decide : ¬ 3 ≤ 2) (h.trans (hg s).totalDegree_le)
  apply generic_both hp (hD.mul (IsHomogeneous.prod Finset.univ g (fun _ => 2)
    (fun i _ => hg i))) (fun h => (hp.dvd_or_dvd h).elim hnd hprod)
  intro x hx
  rw [map_mul, map_prod] at hx
  have hline := he x (left_ne_zero_of_mul hx)
  refine ⟨fun hz => hline (hz.symm ▸ zero_mem _), ?_, hline⟩
  intro s hs
  apply right_ne_zero_of_mul hx
  exact Finset.prod_eq_zero (Finset.mem_univ s) (congrFun hs 0)

theorem generic_in_basis {F : CubicPolynomial N} (hN : 5 ≤ N) (hF : F.IsHomogeneous 3)
    (hiso : HasIsolatedGradientZero F) (hkm : N = 3*k+m)
    (b : Basis (BlockIndex k m) ℂ (CoordinateSpace N))
    (hf : ∀ s, (f s).IsHomogeneous 3) (hsum : polynomialInBasis F b = ∑ s, part f s) :
    Generically 0 (RegularAt (polynomialInBasis F b)) ∧
    Generically (polynomialInBasis F b) (RegularAt (polynomialInBasis F b)) :=
  generic_regular (by omega) hf hsum (BlockHessian.homogeneous_in_basis hF b)
    (basis_prime (by omega) hF hiso b) (basis_partials_ne hF hiso b)

theorem regular_ranks {x : Space k m} (hx : x ≠ 0) (hr : RegularAt F x) :
    finrank ℂ (sharp m (grad F x)).range = 2*k ∧
    finrank ℂ (ProjectiveRank.quotientSharp (sharp m (grad F x)) (ℂ ∙ x)).range = 2*k := by
  rw [rank_sharp, rank_projective _ hx, ite_eq_right hr.2]
  simp [hr.1]

end NcCubic.BlockRank
