/- With two blocks in dimension six there are no central variables.
Any decomposition of a smooth cubic has smooth ternary summands. -/
module

public import NcCubic.PaperEllipticPoisson

@[expose] public noncomputable section
namespace NcCubic.Paper.HessianPlane
open Module MvPolynomial
open BlockRank (Potentials)
open PlaneGradient (total restrict extend)
open ResidualZero (FixedSmooth)
open Geometry.CanonicalHypersurface (smooth_iff_isolated_gradient)
open Join (slot)

abbrev V := CoordinateSpace 6

def Separated (F : CubicPolynomial 6) : Prop :=
  ∃ (b : Split.Basis) (g : Split.Forms), FixedSmooth g ∧ polynomialInBasis F b = Split.equation g

theorem recover (f : Potentials 2 0) : Split.potentials (fun s => restrict (f s)) = f := by
  have he : (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 0) (R := ℂ)).comp
      (aeval (Sum.elim X (0 : Fin 0 → MvPolynomial (Fin 3) ℂ))) = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    rintro (i|i)
    · simp
    · exact Fin.elim0 i
  funext s
  exact DFunLike.congr_fun he (f s)

theorem recover_degree (f : Potentials 2 0) (hf : ∀ s, (f s).IsHomogeneous 3) (s) :
    (restrict (f s)).IsHomogeneous 3 := by
  refine (hf s).aeval (Sum.elim X (0 : Fin 0 → MvPolynomial (Fin 3) ℂ)) (n := 1) ?_
  rintro (i|i)
  · exact isHomogeneous_X _ _
  · exact Fin.elim0 i

theorem smooth_forms (g : Split.Forms) (hg : ∀ s, (g s).IsHomogeneous 3)
    (hi : Degeneracy.Isolated (Split.equation g)) : FixedSmooth g := by
  intro s
  have hs : HasIsolatedGradientZero (g s) := by
    intro x hx
    have hy : extend (m := 0) s x = 0 := by
      apply hi
      rintro (⟨t,i⟩|j)
      · change eval (extend s x) (pderiv (slot t i) (Split.equation g)) = 0
        rw [Split.partials g t i,eval_rename]
        by_cases h : t = s
        · subst t
          simpa [Function.comp_def,extend,slot] using hx i
        have hd : (pderiv i (g t)).IsHomogeneous 2 := (hg t).pderiv
        have hz : (pderiv i (g t)).coeff 0 = 0 := hd.coeff_eq_zero (by simp)
        have he : extend (m := 0) s x ∘ slot t = 0 := by
          ext j
          simp [extend,slot,h]
        rw [he]
        simpa [constantCoeff] using hz
      · exact Fin.elim0 j
    funext i
    simpa [extend] using congrFun hy (Sum.inl (s,i))
  have hn := (CubicLocus.prime_cubic (by simp) (hg s) hs).ne_zero
  exact ⟨hg s,hn,(smooth_iff_isolated_gradient (n := 1) _ (hg s) hn).mpr hs⟩

variable {F : CubicPolynomial 6}

theorem from_blocks (hi : HasIsolatedGradientZero F) (b : Split.Basis)
    (f : Potentials 2 0) (hf : ∀ s, (f s).IsHomogeneous 3)
    (he : polynomialInBasis F b = total f) :
    ∃ (g : Split.Forms) (_hg : FixedSmooth g) (_e : polynomialInBasis F b = Split.equation g),
      Split.potentials g = f := by
  let g : Split.Forms := fun s => restrict (f s)
  have h : Split.potentials g = f := recover f
  have e : polynomialInBasis F b = Split.equation g := by rw [Split.equation,h,he]
  refine ⟨g,smooth_forms g (recover_degree f hf) ?_,e,h⟩
  rw [← e]
  exact (PlaneGradient.isolated_in_basis_iff F b).mpr hi

theorem identify (hi : HasIsolatedGradientZero F) (D : BlockData F) (hk : D.k = 2) :
    ∃ (b : Split.Basis) (g : Split.Forms) (hg : FixedSmooth g)
      (e : polynomialInBasis F b = Split.equation g), D = Split.datum hg b e := by
  have hm : D.m = 0 := by have := D.size_eq; omega
  obtain ⟨k,m,hk',he,b,f,hf,hs⟩ := D
  change k = 2 at hk
  change m = 0 at hm
  subst k m
  obtain ⟨g,hg,e,rfl⟩ := from_blocks hi b f hf hs
  exact ⟨b,g,hg,e,rfl⟩

end NcCubic.Paper.HessianPlane
