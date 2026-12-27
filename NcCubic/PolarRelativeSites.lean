/- One big fppf site simultaneously for the relative stack and all
the fixed fibres. The construction permits further prescribed schemes. -/
module
public import NcCubic.PolarRelativeGerbe
public import NcCubic.PolarRelativeRealize

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open SchemeOrbit Family RelativeScheme
open ProjectiveAut (Poisson)

theorem many_sites {ι : Type} (G : ι → GroupoidScheme Base)
    (D : Set Scheme.{0}) [Small.{0} D] :
    ∃ C : BigFppfSite.{0}, (∀ i, Suitable C (G i)) ∧ ∀ X ∈ D, C.Contains X := by
  let U := Set.range fun i => (G i).objects.left
  let R := Set.range fun i => (G i).arrows.left
  let P := Set.range fun i => (pullback (G i).source (G i).target).left
  obtain ⟨C,h⟩ := BigFppfSite.exists_containing
    (insert Base (insert (⊤_ Scheme.{0}) (U ∪ (R ∪ (P ∪ D)))))
  refine ⟨C,fun i => ⟨h _ (.inl rfl),h _ ?_,h _ ?_,h _ ?_,h _ (.inr (.inl rfl))⟩,
    fun X hx => h X (.inr (.inr (.inr (.inr (.inr hx)))))⟩
  · exact .inr (.inr (.inl ⟨i,rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨i,rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨i,rfl⟩))))

variable {n : ℕ}

structure Sites (C : BigFppfSite.{0}) (hN : 0 < n + 1) : Prop where
  pair : Suitable C (pairPresentation hN)
  cubic : Suitable C (cubicPresentation hN)
  base : Suitable C (schemePresentation pt)
  poisson (F : Equation (n+1) ℂ) : Suitable C (schemePresentation (Poisson F))
  residual (F : Equation (n+1) ℂ) : Suitable C (gerbe F)
  fixed (F : Equation (n+1) ℂ) : Suitable C (ProjectiveAut.presentation F hN)

private inductive Index (n : ℕ)
| pair | cubic | base
| poisson (F : Equation (n+1) ℂ)
| residual (F : Equation (n+1) ℂ)
| fixed (F : Equation (n+1) ℂ)

private def family (hN : 0 < n+1) : Index n → GroupoidScheme Base
| .pair => pairPresentation hN
| .cubic => cubicPresentation hN
| .base => schemePresentation pt
| .poisson F => schemePresentation (Poisson F)
| .residual F => gerbe F
| .fixed F => ProjectiveAut.presentation F hN

theorem exists_sites_aux (hN : 0 < n+1) (D : Set Scheme.{0}) [Small.{0} D] :
    ∃ C : BigFppfSite.{0}, Sites C hN ∧ ∀ X ∈ D, C.Contains X := by
  obtain ⟨C,h,d⟩ := many_sites (family hN) D
  exact ⟨C,⟨h .pair,h .cubic,h .base,fun F => h (.poisson F),fun F => h (.residual F),
    fun F => h (.fixed F)⟩,d⟩

theorem exists_sites (hN : 0 < n+1) : ∃ C : BigFppfSite.{0}, Sites C hN := by
  obtain ⟨C,h,-⟩ := exists_sites_aux hN ∅
  exact ⟨C,h⟩

end NcCubic.Paper.RelativeFibre
