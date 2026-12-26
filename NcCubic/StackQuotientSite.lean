/- The site for a groupoid presentation may be chosen to include any
additional small family of schemes. The same site can then be used for
several quotient stacks and the maps between them. -/
module
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids

variable {S : Scheme.{0}} (C : BigFppfSite.{0}) (G : GroupoidScheme S)

structure Suitable : Prop where
  base : C.Contains S
  objects : C.Contains G.objects.left
  arrows : C.Contains G.arrows.left
  pairs : C.Contains (pullback G.source G.target).left
  terminal : C.Contains (⊤_ Scheme.{0})

theorem exists_site_aux (G : GroupoidScheme S) (D : Set Scheme.{0}) [Small.{0} D] :
    ∃ C : BigFppfSite.{0}, Suitable C G ∧ ∀ X ∈ D, C.Contains X := by
  obtain ⟨B,hB⟩ := BigFppfSite.exists_containing
    (insert S (insert G.objects.left (insert G.arrows.left
      (insert (pullback G.source G.target).left (insert (⊤_ Scheme.{0}) D)))))
  refine ⟨B,⟨hB _ ?_,hB _ ?_,hB _ ?_,hB _ ?_,hB _ ?_⟩,fun X h => hB X ?_⟩ <;> simp_all

theorem exists_site : ∃ C : BigFppfSite.{0}, Suitable C G := by
  obtain ⟨B,hB,-⟩ := exists_site_aux G ∅
  exact ⟨B,hB⟩

theorem exists_common_site (H : GroupoidScheme S) :
    ∃ C : BigFppfSite.{0}, Suitable C G ∧ Suitable C H := by
  obtain ⟨B,hB,h⟩ := exists_site_aux G
    {H.objects.left,H.arrows.left,(pullback H.source H.target).left}
  exact ⟨B,hB,hB.base,h _ (by simp),h _ (by simp),h _ (by simp),hB.terminal⟩

end NcCubic.Paper.StackQuotient
