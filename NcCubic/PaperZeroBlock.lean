/- A-v66, Proposition pg-zero-restriction. -/
module

public import NcCubic.CubicLocus
public import NcCubic.Statement
public import NcCubic.PolynomialCoordinates
public import NcCubic.PolynomialBlocks
public import NcCubic.BlockContraction
public import NcCubic.Geometry.CanonicalHypersurface
public import NcCubic.Geometry.RepresentativeUniqueness
public import NcCubic.ExteriorComparison
public import NcCubic.BlockNonzero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.PlaneGradient
open MvPolynomial

/-- A homogeneous system in r variables whose common zero is isolated
requires at least r equations. Multiplicities in the index set are allowed. -/
theorem card_le {σ ι : Type} [Fintype σ] [Fintype ι]
    (g : ι → MvPolynomial σ ℂ) {d : ℕ} (hd : d ≠ 0)
    (hg : ∀ i, (g i).IsHomogeneous d)
    (hiso : ∀ x, (∀ i, eval x (g i) = 0) → x = 0) :
    Fintype.card σ ≤ Fintype.card ι := by
  classical
  let S := Finset.univ.image g
  have hS : (S : Set (MvPolynomial σ ℂ)) = Set.range g := by simp [S]
  have hp : Ideal.span (Set.range g) ≠ ⊤ := fun h =>
    (GradientSyzygy.radical_span_isMaximal g hd hg hiso).ne_top (Ideal.radical_eq_top.mpr h)
  have hb := CubicLocus.card_le_of_isolated g hd hg hiso S (by rwa [hS]) (by rw [hS])
  exact hb.trans (Finset.card_image_le.trans (by simp))

variable {k m : ℕ}

def along (s : Fin k) : BlockIndex k m → MvPolynomial (Fin 3) ℂ :=
  Sum.elim (fun p => if p.1 = s then X p.2 else 0) 0

def extend (s : Fin k) (x : Fin 3 → ℂ) : BlockIndex k m → ℂ :=
  Sum.elim (fun p => if p.1 = s then x p.2 else 0) 0

theorem eval_along (s : Fin k) (x : Fin 3 → ℂ) (G : MvPolynomial (BlockIndex k m) ℂ) :
    eval x (aeval (along s) G) = eval (extend s x) G := by
  have h : (aeval x).comp (aeval (along (m := m) s) (R := ℂ)) = aeval (extend s x) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨t, i⟩ | i)
    · by_cases h : t = s <;> simp [along, extend, h]
    · simp [along, extend]
  exact DFunLike.congr_fun h G

theorem along_linear (s : Fin k) (i : BlockIndex k m) : (along s i).IsHomogeneous 1 := by
  rcases i with ⟨t,j⟩ | i
  · by_cases h : t = s <;> simp [along, h, isHomogeneous_X, isHomogeneous_zero]
  · exact isHomogeneous_zero _ _ _

def restrict (g : MvPolynomial (Fin 3 ⊕ Fin m) ℂ) : MvPolynomial (Fin 3) ℂ :=
  aeval (Sum.elim X 0) g

theorem restrict_deriv (g : MvPolynomial (Fin 3 ⊕ Fin m) ℂ) (i : Fin 3) :
    pderiv i (restrict g) = restrict (pderiv (.inl i) g) := by
  unfold restrict
  rw [pderiv_aeval, Fintype.sum_sum_type]
  simp [pderiv_X, Pi.single_apply]

def total (f : Fin k → MvPolynomial (Fin 3 ⊕ Fin m) ℂ) :=
  ∑ t, rename (blockVariable t) (f t)

theorem total_homogeneous (f : Fin k → MvPolynomial (Fin 3 ⊕ Fin m) ℂ)
    (hf : ∀ t, (f t).IsHomogeneous 3) :
    (total f).IsHomogeneous 3 :=
  IsHomogeneous.sum _ _ _ fun t _ => (hf t).rename_isHomogeneous

theorem active_vanish (f : Fin k → MvPolynomial (Fin 3 ⊕ Fin m) ℂ)
    (hf : ∀ t, (f t).IsHomogeneous 3) (s : Fin k) (h : restrict (f s) = 0)
    (t : Fin k) (i : Fin 3) :
    aeval (along s) (pderiv (.inl (t,i)) (total f)) = 0 := by
  rw [total, pderiv_block_sum]
  change aeval (along s) (pderiv (blockVariable t (.inl i)) (rename (blockVariable t) (f t))) = 0
  rw [pderiv_rename (PolynomialBlocks.blockVariable_injective t), aeval_rename]
  by_cases hts : t = s
  · subst t
    have hh : along s ∘ blockVariable (m := m) s = Sum.elim X 0 := by
      funext a
      cases a <;> simp [along, blockVariable]
    rw [hh]
    change restrict (pderiv (.inl i) (f s)) = 0
    rw [← restrict_deriv, h, map_zero]
  · have hh : along s ∘ blockVariable (m := m) t = 0 := by
      funext a
      cases a <;> simp [along, blockVariable, hts]
    rw [hh, aeval_zero]
    have hd : (pderiv (Sum.inl i) (f t)).IsHomogeneous 2 := (hf t).pderiv
    have hc : (pderiv (Sum.inl i) (f t)).coeff 0 = 0 := hd.coeff_eq_zero (by simp)
    simp [constantCoeff, hc]

theorem three_le (f : Fin k → MvPolynomial (Fin 3 ⊕ Fin m) ℂ)
    (hf : ∀ t, (f t).IsHomogeneous 3)
    (hiso : ∀ x, (∀ i, eval x (pderiv i (total f)) = 0) → x = 0)
    (s : Fin k) (h : restrict (f s) = 0) : 3 ≤ m := by
  let g : Fin m → MvPolynomial (Fin 3) ℂ := fun i => aeval (along s) (pderiv (.inr i) (total f))
  have ht := total_homogeneous f hf
  have hg (i : Fin m) : (g i).IsHomogeneous 2 :=
    (ht.pderiv (i := Sum.inr i)).aeval _ (along_linear s)
  have hgiso : ∀ x, (∀ i, eval x (g i) = 0) → x = 0 := by
    intro x hx
    have hy : extend (m := m) s x = 0 := by
      apply hiso
      rintro (⟨t,i⟩ | i) <;> rw [← eval_along]
      · rw [active_vanish f hf s h t i, map_zero]
      · exact hx i
    funext i
    simpa [extend] using congrFun hy (Sum.inl (s,i))
  simpa only [Fintype.card_fin] using card_le g (by decide : 2 ≠ 0) hg hgiso

variable {N : ℕ}

theorem eval_in_basis (F : CubicPolynomial N)
    (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N)) (x : BlockIndex k m → ℂ) :
    eval x (polynomialInBasis F b) = eval (b.equivFun.symm x) F := by
  have h : (aeval x).comp (aeval (fun i : Fin N => ∑ j : BlockIndex k m, C ((b j) i) * X j)
      (R := ℂ)) = aeval (b.equivFun.symm x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Module.Basis.equivFun_symm_apply, Finset.sum_apply, mul_comm]
  exact DFunLike.congr_fun h F

/-- Isolatedness of the gradient zero survives an arbitrary change to block coordinates. -/
theorem isolated_in_basis_iff (F : CubicPolynomial N)
    (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N)) :
    (∀ x, (∀ i, eval x (pderiv i (polynomialInBasis F b)) = 0) → x = 0) ↔
      HasIsolatedGradientZero F := by
  constructor
  · intro h y hy
    apply b.equivFun.map_eq_zero_iff.mp
    apply h
    intro j
    simp [pderiv_polynomialInBasis, eval_in_basis, hy]
  · intro h x hx
    apply b.equivFun.symm.map_eq_zero_iff.mp
    apply h
    let D : Covector N := ∑ i, eval (b.equivFun.symm x) (pderiv i F) • coordinateCovector i
    have hD : D = 0 := by
      apply b.ext
      intro j
      simpa [D, LinearMap.sum_apply, coordinateCovector, pderiv_polynomialInBasis,
        eval_in_basis, mul_comm] using hx j
    intro i
    simpa [D, LinearMap.sum_apply, coordinateCovector, Pi.single_apply] using
      DFunLike.congr_fun hD (Pi.single i 1)

/-- The two cubic potentials in the sharp nine-variable example, in order a, b. -/
def sharp (s : Fin 2) : MvPolynomial (Fin 3 ⊕ Fin 3) ℂ :=
  if s = 0 then
    ∑ i : Fin 3, (X (.inr i) * X (.inl i) ^ 2 + X (.inr i) ^ 3)
  else ∑ i : Fin 3, X (.inl i) ^ 3

theorem sharp_homogeneous (s : Fin 2) : (sharp s).IsHomogeneous 3 := by
  unfold sharp
  split
  · apply IsHomogeneous.sum
    intro i _
    exact ((isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).pow 2)).add
      ((isHomogeneous_X _ _).pow 3)
  · exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).pow 3

theorem sharp_restrict : restrict (sharp 0) = 0 := by
  simp [restrict, sharp]

theorem sharp_total : total sharp =
    (∑ i : Fin 3, (X (.inr i) * X (.inl (0,i)) ^ 2 + X (.inr i) ^ 3)) +
      (∑ i : Fin 3, X (.inl (1,i)) ^ 3) := by
  simp [total, Fin.sum_univ_two, sharp, blockVariable]

theorem sharp_a (i : Fin 3) :
    pderiv (.inl (0,i)) (total sharp) = 2 * X (.inr i) * X (.inl (0,i)) := by
  simp [sharp_total, pderiv_X, Pi.single_apply, mul_ite]
  ring

theorem sharp_u (i : Fin 3) :
    pderiv (.inr i) (total sharp) = X (.inl (0,i)) ^ 2 + 3 * X (.inr i) ^ 2 := by
  simp [sharp_total, pderiv_X, Pi.single_apply, mul_ite,
    Finset.sum_add_distrib]

theorem sharp_b (i : Fin 3) :
    pderiv (.inl (1,i)) (total sharp) = 3 * X (.inl (1,i)) ^ 2 := by
  simp [sharp_total, pderiv_X, Pi.single_apply, mul_ite]

theorem sharp_isolated (x : BlockIndex 2 3 → ℂ)
    (hx : ∀ i, eval x (pderiv i (total sharp)) = 0) : x = 0 := by
  have hau (i : Fin 3) : x (.inl (0,i)) = 0 ∧ x (.inr i) = 0 := by
    have ha := hx (.inl (0,i))
    have hu := hx (.inr i)
    rw [sharp_a] at ha
    rw [sharp_u] at hu
    simp at ha hu
    rcases ha with hu0 | ha0
    · exact ⟨by simpa [hu0] using hu, hu0⟩
    · exact ⟨ha0, by simpa [ha0] using hu⟩
  funext j
  rcases j with ⟨s,i⟩ | i
  · fin_cases s
    · exact (hau i).1
    · have hb := hx (.inl (1,i))
      rw [sharp_b] at hb
      simpa using hb
  · exact (hau i).2

theorem from_basis_homogeneous (G : MvPolynomial (BlockIndex k m) ℂ)
    (hG : G.IsHomogeneous 3) (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N)) :
    (polynomialFromBasis b G).IsHomogeneous 3 := by
  exact hG.aeval (fun j => ∑ i : Fin N, C (b.repr (Pi.single i 1) j) * X i)
    (fun _ => IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _)

end NcCubic.Paper.PlaneGradient

namespace NcCubic.Paper
open MvPolynomial AlgebraicGeometry CategoryTheory PlaneGradient Geometry.CanonicalHypersurface

/-- In block normal form a vanishing ternary restriction forces at least three
central variables. The sharp example has exactly two blocks and three central
variables, a smooth projective hypersurface, and a nonzero normal-form tensor. -/
def ZeroBlockStatement : Prop :=
  (∀ (n k m : ℕ) (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+2)))
      (f : Fin k → MvPolynomial (Fin 3 ⊕ Fin m) ℂ),
    (∀ t, (f t).IsHomogeneous 3) → polynomialInBasis F b = total f →
    ∀ s, restrict (f s) = 0 → 3 ≤ m) ∧
  (restrict (sharp 0) = 0 ∧ (∀ t, (sharp t).IsHomogeneous 3) ∧
    ∃ (F : CubicPolynomial 9) (hF : F.IsHomogeneous 3)
      (P : Trivector 9) (b : Module.Basis (BlockIndex 2 3) ℂ (CoordinateSpace 9)),
      F ≠ 0 ∧ Smooth (embedding F hF ≫
        Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ 8) ∧
      polynomialInBasis F b = total sharp ∧ HasBlockTrivector P b ∧ P ≠ 0 ∧
      SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients F P)))

theorem zeroBlock : ZeroBlockStatement := by
  refine ⟨?_, sharp_restrict, sharp_homogeneous, ?_⟩
  · intro n k m F hF hne hs b f hf hsum s h
    have hiso := (isolated_in_basis_iff F b).mpr
      ((smooth_iff_isolated_gradient F hF hne).mp hs)
    rw [hsum] at hiso
    exact three_le f hf hiso s h
  · let e : Fin 9 ≃ BlockIndex 2 3 := Fintype.equivOfCardEq (by simp [BlockIndex])
    let b := (Pi.basisFun ℂ (Fin 9)).reindex e
    let F := polynomialFromBasis b (total sharp)
    have hF : F.IsHomogeneous 3 :=
      from_basis_homogeneous _ (total_homogeneous sharp sharp_homogeneous) b
    have hsum : polynomialInBasis F b = total sharp :=
      (polynomialBasisEquiv b).apply_symm_apply _
    have hiso : HasIsolatedGradientZero F := by
      apply (isolated_in_basis_iff F b).mp
      rw [hsum]
      exact sharp_isolated
    have hne := Geometry.polynomial_ne_zero_of_isolated_gradient (by decide : 0 < 9) hiso
    let P := exteriorTrivectorEquiv 9
      (∑ s : Fin 2, exteriorPower.ιMulti ℂ 3 (fun j => b (.inl (s,j))))
    have hb : HasBlockTrivector P b :=
      (hasBlockTrivector_iff_exterior P b).mpr ((exteriorTrivectorEquiv 9).symm_apply_apply _)
    have hn : HasBlockNormalForm F P :=
      ⟨2, 3, by decide, rfl, b, sharp, sharp_homogeneous, hb, hsum⟩
    exact ⟨F, hF, P, b, hne, (smooth_iff_isolated_gradient (n := 7) F hF hne).mpr hiso,
      hsum, hb, normalForm_trivector_ne_zero hn, normalForm_satisfiesJacobi F P hn⟩

end NcCubic.Paper
