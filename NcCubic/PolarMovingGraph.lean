/- Geometric arrows which admit a matrix lift over the base. Their
realizations are precisely the isomorphisms preserving the bivector
whose underlying cubic isomorphisms admit such a lift. -/
module
public import NcCubic.PolarSpreadPoints
public import NcCubic.PaperRelativePGLChangeArrow

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family RelativePGL JacobiEquations
open SchemeAut (over)
open RelativePGL.LinearChange (Pushes overIso)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- Isomorphisms of the underlying schemes over the given base
preserving brackets on every common affine refinement. -/
abbrev PairIso (X Y : Representative (n+1) A) :=
  {φ : over X.equation ≅ over Y.equation //
    Pushes X.equation Y.equation φ
      (X.equation.bivector X.tensor) (Y.equation.bivector Y.tensor)}

theorem Induces.pushes_iff {F G : Equation (n+1) A} {φ : over F ≅ over G}
    {g : Change (n+1) A} (h : Induces φ g) (hN : 5 ≤ n+1)
    (P Q : Exterior (n+1) A) :
    Pushes F G φ (F.bivector P) (G.bivector Q) ↔ Change.tensor g P = Q := by
  obtain ⟨hg,rfl⟩ := h
  exact LinearChange.pushes_iff _ _ g hg hN P Q


abbrev PairArrows (X Y : Representative (n+1) A) :=
  {m : Point (n+1) A // GeometricArrow m X Y}

variable {X Y Z : Representative (n+1) A}

def realize (m : PairArrows X Y) : PairIso X Y :=
  ⟨overIso X.equation Y.equation m.property.choose m.property.choose_spec.2.choose,
    m.property.choose_spec.2.choose_spec⟩

theorem realize_spec (m : PairArrows X Y) :
    ∃ g, Point.change g = m.val ∧ Induces (realize m).val g :=
  ⟨_,m.property.choose_spec.1,m.property.choose_spec.2.choose,rfl⟩

theorem realize_iff (hN : 2 ≤ n+1) (m : PairArrows X Y) (φ : PairIso X Y)
    {g : Change (n+1) A} (hg : Induces φ.val g) :
    realize m = φ ↔ m.val = Point.change g := by
  obtain ⟨k,hk,h⟩ := realize_spec m
  rw [Subtype.ext_iff,h.pgl_iff hN hg,hk]

theorem realize_injective (hN : 2 ≤ n+1) (X Y : Representative (n+1) A) :
    Function.Injective (realize (X:=X) (Y:=Y)) := by
  intro m l h
  obtain ⟨k,hk,hl⟩ := realize_spec l
  exact Subtype.ext (((realize_iff hN m _ hl).mp h).trans hk)

theorem realize_range (hN : 2 ≤ n+1) (φ : PairIso X Y) :
    (∃ m : PairArrows X Y, realize m = φ) ↔ IsLinear φ.val := by
  constructor
  · rintro ⟨m,rfl⟩
    obtain ⟨g,_,hg⟩ := realize_spec m
    exact ⟨g,hg⟩
  rintro ⟨g,hg⟩
  have hx : GeometricArrow (Point.change g) X Y := by
    obtain ⟨hc,he⟩ := hg
    refine ⟨g,rfl,hc,?_⟩
    rw [he]
    exact φ.property
  exact ⟨⟨_,hx⟩,(realize_iff hN _ _ hg).mpr rfl⟩

end NcCubic.Paper.Moving
