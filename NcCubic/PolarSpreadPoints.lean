/- Equality of represented changes of coordinates is equivalent to
equality of the actual isomorphisms. These formulations use the
points of the affine and projective group schemes. -/
module
public import NcCubic.PolarSpreadFaithful
public import NcCubic.PaperRelativePGLFunctor
public import NcCubic.PaperRelativeGroupFunctor

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family
open SchemeAut (over)
variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
  {F G : Equation (n+1) A} {φ ψ : over F ≅ over G} {g k : Change (n+1) A}

theorem Induces.pgl_iff (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces ψ k) :
    φ = ψ ↔ RelativePGL.Point.change g = RelativePGL.Point.change k := by
  rw [RelativePGL.Point.change_eq_iff]
  exact h.projective_iff hN h'

theorem Induces.group_iff (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces ψ k) :
    φ = ψ ↔ RelativeGroup.Point.change g = RelativeGroup.Point.change k := by
  rw [RelativeGroup.Point.change_eq_iff]
  refine ⟨fun he => ((h.eq_iff_center hN h').mp he).exists,?_⟩
  rintro ⟨u,rfl⟩
  exact (h.mul_center u).equal h'

theorem Induces.pgl_eq (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces φ k) :
    RelativePGL.Point.change g = RelativePGL.Point.change k :=
  (h.pgl_iff hN h').mp rfl

theorem IsLinear.pgl_unique (hN : 2 ≤ n+1) (h : IsLinear φ) :
    ∃! x : RelativePGL.Point (n+1) A, ∃ g, Induces φ g ∧ RelativePGL.Point.change g = x := by
  obtain ⟨g,hg⟩ := h
  refine ⟨_,⟨g,hg,rfl⟩,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  exact hk.pgl_eq hN hg

theorem Induces.group_eq (hN : 2 ≤ n+1) (h : Induces φ g) (h' : Induces φ k) :
    RelativeGroup.Point.change g = RelativeGroup.Point.change k :=
  (h.group_iff hN h').mp rfl

theorem IsLinear.group_unique (hN : 2 ≤ n+1) (h : IsLinear φ) :
    ∃! x : RelativeGroup.Point (n+1) A, ∃ g, Induces φ g ∧ RelativeGroup.Point.change g = x := by
  obtain ⟨g,hg⟩ := h
  refine ⟨_,⟨g,hg,rfl⟩,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  exact hk.group_eq hN hg

end NcCubic.Paper.Moving
