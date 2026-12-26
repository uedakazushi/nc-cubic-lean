/- The critical ideals in block coordinates and their free homogeneous bases. -/
module

public import NcCubic.PaperCoverQuadrics
public import NcCubic.PaperZeroBlock
public import NcCubic.GenericRank

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial AlgebraicGeometry CategoryTheory
open BlockRank (Potentials Poly)
open PlaneGradient (restrict total)
open Geometry.CanonicalHypersurface (embedding smooth_iff_isolated_gradient)

variable {k m : ℕ}
abbrev BlockPoly (m : ℕ) := MvPolynomial (Fin 3 ⊕ Fin m) ℂ

def SmoothPlane (g : BlockPoly m) : Prop :=
  ∃ h : (restrict g).IsHomogeneous 3, restrict g ≠ 0 ∧
    Smooth (embedding (restrict g) h ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ 2)

def SmoothPlanes (f : Potentials k m) : Prop :=
  (∀ s, (f s).IsHomogeneous 3) ∧ ∀ s, SmoothPlane (f s)

def blockGrad (g : BlockPoly m) (i : Fin 3) : BlockPoly m := pderiv (.inl i) g

def allGrad (f : Potentials k m) (i : Fin k × Fin 3) : Poly k m :=
  pderiv (.inl i) (total f)

theorem allGrad_eq (f : Potentials k m) (s : Fin k) (i : Fin 3) :
    allGrad f (s,i) = rename (blockVariable s) (blockGrad (f s) i) := by
  rw [allGrad, total, pderiv_block_sum]
  exact pderiv_rename (PolynomialBlocks.blockVariable_injective s) (.inl i) (f s)

theorem eval_restrict (g : BlockPoly m) (x : Fin 3 ⊕ Fin m → ℂ)
    (hx : ∀ j, x (.inr j) = 0) :
    eval (fun i => x (.inl i)) (restrict g) = eval x g := by
  have he : (aeval (fun i => x (.inl i))).comp (aeval
      (Sum.elim (X : Fin 3 → MvPolynomial (Fin 3) ℂ) (0 : Fin m → MvPolynomial (Fin 3) ℂ))
      (R := ℂ)) = aeval x := by
    apply MvPolynomial.algHom_ext
    rintro (i | j) <;> simp [hx]
  exact DFunLike.congr_fun he g

theorem SmoothPlane.isolated {g : BlockPoly m} (h : SmoothPlane g)
    (x : Fin 3 ⊕ Fin m → ℂ) (hx : ∀ j, x (.inr j) = 0)
    (hg : ∀ i, eval x (blockGrad g i) = 0) : x = 0 := by
  obtain ⟨hc,hne,hs⟩ := h
  have hi := (smooth_iff_isolated_gradient (n := 1) _ hc hne).mp hs
  have hy : (fun i => x (.inl i)) = 0 := by
    apply hi
    intro i
    rw [PlaneGradient.restrict_deriv, eval_restrict _ x hx]
    exact hg i
  funext j
  rcases j with i | j
  · exact congrFun hy i
  · exact hx j

theorem block_quadrics {g : BlockPoly m} (hc : g.IsHomogeneous 3) (hs : SmoothPlane g) :
    IsQuadraticFamily (Equiv.refl _) (blockGrad g) :=
  ⟨fun _ => hc.pderiv, hs.isolated⟩

theorem total_quadrics {f : Potentials k m} (h : SmoothPlanes f) :
    IsQuadraticFamily (Equiv.refl _) (allGrad f) := by
  refine ⟨fun _ => (PlaneGradient.total_homogeneous f h.1).pderiv, fun x hx hg => ?_⟩
  funext i
  rcases i with ⟨s,i⟩ | j
  · have hs : x ∘ blockVariable s = 0 := by
      apply (h.2 s).isolated _ hx
      intro i
      rw [← eval_rename, ← allGrad_eq]
      exact hg (s,i)
    exact congrFun hs (.inl i)
  · exact hx j

abbrev Chosen (L : Finset (Fin k)) := L × Fin 3
abbrev Remaining (L : Finset (Fin k)) (m : ℕ) := ({s : Fin k // s ∉ L} × Fin 3) ⊕ Fin m

def partition (L : Finset (Fin k)) (m : ℕ) :
    Chosen L ⊕ Remaining L m ≃ BlockIndex k m :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr ((Equiv.sumProdDistrib _ _ _).symm.trans
      (Equiv.prodCongr (Equiv.sumCompl (fun s => s ∈ L)) (Equiv.refl _))) (Equiv.refl _))

def partialGrad (f : Potentials k m) (L : Finset (Fin k)) (a : Chosen L) : Poly k m :=
  allGrad f (a.1.val, a.2)

theorem partial_quadrics {f : Potentials k m} (h : SmoothPlanes f) (L : Finset (Fin k)) :
    IsQuadraticFamily (partition L m) (partialGrad f L) := by
  refine ⟨fun _ => (PlaneGradient.total_homogeneous f h.1).pderiv, fun x hx hg => ?_⟩
  have hu : ∀ j, x (.inr j) = 0 := fun j => hx (.inr j)
  funext i
  rcases i with ⟨s,i⟩ | j
  · by_cases hs : s ∈ L
    · have hz : x ∘ blockVariable s = 0 := by
        apply (h.2 s).isolated _ hu
        intro i
        rw [← eval_rename, ← allGrad_eq]
        exact hg (⟨s,hs⟩,i)
      exact congrFun hz (.inl i)
    · exact hx (.inl (⟨s,hs⟩,i))
  · exact hu j

theorem block_basis {g : BlockPoly m} (hc : g.IsHomogeneous 3) (hs : SmoothPlane g) :
    HasParameterBasis Sum.inr (Ideal.span (Set.range (blockGrad g))) (Fin 3 → Fin 2) :=
  by simpa only [Equiv.refl_apply] using free_quadrics (Equiv.refl _) _ (block_quadrics hc hs)

theorem total_basis {f : Potentials k m} (h : SmoothPlanes f) :
    HasParameterBasis Sum.inr (Ideal.span (Set.range (allGrad f))) (Fin k × Fin 3 → Fin 2) :=
  by simpa only [Equiv.refl_apply] using free_quadrics (Equiv.refl _) _ (total_quadrics h)

theorem partial_basis {f : Potentials k m} (h : SmoothPlanes f) (L : Finset (Fin k)) :
    HasParameterBasis (fun i => partition L m (.inr i))
      (Ideal.span (Set.range (partialGrad f L))) (Chosen L → Fin 2) :=
  free_quadrics _ _ (partial_quadrics h L)

end NcCubic.Paper.CriticalCover
