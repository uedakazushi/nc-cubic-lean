/- Over every local complex algebra, the arrows between two represented
pairs are precisely the scheme isomorphisms preserving their bivectors.
This also applies on the Jacobi locus, without any reducedness hypothesis. -/
module
public import NcCubic.PolarMovingPush
public import NcCubic.PolarMovingFinal

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family RelativePGL
open SchemeAut (over)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

variable {n : ℕ} (hN : 5 ≤ n+1)
  {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [IsLocalRing A] [IsLocalRing B]

include hN in
theorem unique_projective (F G : Equation (n+1) A) (φ : over F ≅ over G) :
    ∃! m : Point (n+1) A, ∃ g, Induces φ g ∧ Point.change g = m :=
  (local_linear hN F G φ).pgl_unique (by omega)

/-- Realization is bijective on local bases, even over rings with nilpotents. -/
def pairEquiv (X Y : Representative (n+1) A) : PairArrows X Y ≃ PairIso X Y :=
  Equiv.ofBijective realize ⟨realize_injective (by omega) X Y,
    fun u => (realize_range (by omega) u).mpr (local_linear hN _ _ u.val)⟩

variable {X Y Z : Representative (n+1) A}

theorem pairEquiv_spec (m : PairArrows X Y) :
    ∃ g, Point.change g = m.val ∧ Induces (pairEquiv hN X Y m).val g :=
  realize_spec m

theorem pairEquiv_iff (m : PairArrows X Y) (u : PairIso X Y)
    {g : Change (n+1) A} (hg : Induces u.val g) :
    pairEquiv hN X Y m = u ↔ m.val = Point.change g :=
  realize_iff (by omega) m u hg

theorem pairEquiv_base (m : PairArrows X Y) (f : A →ₐ[ℂ] B) :
    pairEquiv hN _ _ (m.base f) = (pairEquiv hN X Y m).base f :=
  realize_base (by omega) m f

theorem pairEquiv_symm_base (u : PairIso X Y) (f : A →ₐ[ℂ] B) :
    (pairEquiv hN _ _).symm (u.base f) = ((pairEquiv hN X Y).symm u).base f := by
  apply (pairEquiv hN _ _).injective
  rw [pairEquiv_base,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem pairEquiv_one (m : PairArrows X X) (h : m.val = 1) :
    (pairEquiv hN X X m).val = Iso.refl _ := by
  obtain ⟨g,hg,hu⟩ := pairEquiv_spec hN m
  exact (hu.pgl_iff (by omega) (Induces.refl X.equation)).mpr (hg.trans h)

theorem pairEquiv_mul (m : PairArrows X Y) (l : PairArrows Y Z) (k : PairArrows X Z)
    (h : k.val = l.val * m.val) :
    (pairEquiv hN X Z k).val = (pairEquiv hN X Y m).val ≪≫ (pairEquiv hN Y Z l).val := by
  obtain ⟨g,hg,hu⟩ := pairEquiv_spec hN m
  obtain ⟨g',hg',hv⟩ := pairEquiv_spec hN l
  obtain ⟨g'',hg'',hw⟩ := pairEquiv_spec hN k
  apply (hw.pgl_iff (by omega) (hu.trans hv)).mpr
  rw [Point.change_mul,hg,hg',hg'',h]

theorem pairEquiv_inv (m : PairArrows X Y) (l : PairArrows Y X) (h : l.val = m.val⁻¹) :
    (pairEquiv hN Y X l).val = (pairEquiv hN X Y m).val.symm := by
  obtain ⟨g,hg,hu⟩ := pairEquiv_spec hN m
  obtain ⟨g',hg',hv⟩ := pairEquiv_spec hN l
  apply (hv.pgl_iff (by omega) hu.symm).mpr
  rw [Point.change_inv,hg,hg',h]

open LocalTotal

/-- The action groupoid of projective linear matrices has all scheme
isomorphisms preserving the bivectors as its arrows on a local base. -/
def actionEquiv (X Y : Representative (n+1) A) :
    {g : PGLN (n+1) A // g • localClass X = localClass Y} ≃ PairIso X Y :=
  Equiv.trans (Equiv.subtypeEquiv (localEquiv (n+1) A).toEquiv (fun g => by
    change _ ↔ GeometricArrow (localEquiv (n+1) A g) X Y
    rw [← geometric_local hN, MulEquiv.symm_apply_apply])) (pairEquiv hN X Y)

theorem actionEquiv_spec (m : {g : PGLN (n+1) A // g • localClass X = localClass Y}) :
    ∃ g : Change (n+1) A, Matrix.ProjGenLinGroup.mk g.1 = m.val ∧
      Induces (actionEquiv hN X Y m).val g := by
  obtain ⟨k,hk⟩ := local_linear hN _ _ (actionEquiv hN X Y m).val
  refine ⟨k,?_,hk⟩
  apply (localEquiv (n+1) A).injective
  exact (ofClass_project k).trans ((pairEquiv_iff hN _ _ hk).mp rfl).symm

end NcCubic.Paper.Moving
