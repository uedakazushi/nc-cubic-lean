/- The local arrow bijection for actual Poisson structures. On any affine
base a bracket-preserving scheme isomorphism identifies the two Jacobi
ideals, so that the full zero schemes agree under this identification. -/
module
public import NcCubic.PolarMovingComposition
public import NcCubic.PaperFamilyLocalAction
public import Mathlib.RingTheory.LocalProperties.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family RelativePGL LocalTotal
open SchemeAut (over)
open RelativePGL.LinearChange (Pushes)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (hN : 5 ≤ n+1)
    {X Y : Representative (n+1) A}

include hN in
theorem PairIso.ideal_local [IsLocalRing A] (u : PairIso X Y) :
    ideal (localClass X) = ideal (localClass Y) := by
  let g := (actionEquiv hN X Y).symm u
  exact (ideal_action g.val (localClass X)).symm.trans (congrArg ideal g.property)

include hN in
theorem PairIso.ideal_eq (u : PairIso X Y) : ideal (localClass X) = ideal (localClass Y) := by
  apply Ideal.eq_of_localization_maximal
  intro p hp
  rw [← ideal_base,← ideal_base]
  exact (u.base (IsScalarTower.toAlgHom ℂ A (Localization.AtPrime p))).ideal_local hN

include hN in
theorem PairIso.schoutenIdeal_eq (u : PairIso X Y) :
    X.equation.schoutenIdeal X.tensor = Y.equation.schoutenIdeal Y.tensor := by
  rw [Equation.schoutenIdeal_eq _ hN,Equation.schoutenIdeal_eq _ hN]
  exact u.ideal_eq hN

include hN in
theorem pushes_poisson_iff (F G : Equation (n+1) A) (φ : over F ≅ over G)
    {D : Bivector F} {E : Bivector G} (h : Pushes F G φ D E) :
    D.Poisson ↔ E.Poisson := by
  obtain ⟨P,rfl⟩ := (F.bivector_bijective hN).surjective D
  obtain ⟨Q,rfl⟩ := (G.bivector_bijective hN).surjective E
  have hu := PairIso.ideal_eq hN (X:=⟨F,P⟩) (Y:=⟨G,Q⟩) ⟨φ,h⟩
  rw [F.bivector_poisson_iff hN,G.bivector_poisson_iff hN]
  exact (ideal_zero_iff ⟨F,P⟩).symm.trans
    ((congrArg (· = ⊥) hu).to_iff.trans (ideal_zero_iff ⟨G,Q⟩))

variable (F G : Equation (n+1) A)

def representative (D : Bivector F) : Representative (n+1) A :=
  ⟨F,(F.representation hN).symm D⟩

theorem representative_bivector (D : Bivector F) :
    F.bivector (representative hN F D).tensor = D :=
  (F.representation hN).apply_symm_apply D

/-- The actual local Poisson pair, encoded by the relative representation. -/
def poissonPoint (D : Bivector F) (h : D.Poisson) : LocalSolutions (n+1) A :=
  ⟨localClass (representative hN F D),by
    rw [ideal_zero_iff]
    apply (F.bivector_poisson_iff hN _).mp
    rwa [representative_bivector]⟩

def underlyingEquiv (D : Bivector F) (E : Bivector G) :
    PairIso (representative hN F D) (representative hN G E) ≃
      {φ : over F ≅ over G // Pushes F G φ D E} :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun φ => by
    change Pushes F G φ (F.bivector (representative hN F D).tensor)
      (G.bivector (representative hN G E).tensor) ↔ Pushes F G φ D E
    rw [representative_bivector,representative_bivector])

variable [IsLocalRing A]

include hN in
theorem unique_pushforward (φ : over F ≅ over G) (D : Bivector F) :
    ∃! E : Bivector G, Pushes F G φ D E := by
  obtain ⟨g,hg,rfl⟩ := exists_change hN F G φ
  exact LinearChange.unique_pushforward F G g hg hN D

def poissonArrowEquiv (D : Bivector F) (E : Bivector G) (hd : D.Poisson) (he : E.Poisson) :
    {g : PGLN (n+1) A // g • poissonPoint hN F D hd = poissonPoint hN G E he} ≃
      {φ : over F ≅ over G // Pushes F G φ D E} :=
  (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => Subtype.ext_iff)).trans
    ((actionEquiv hN _ _).trans (underlyingEquiv hN F G D E))

theorem poissonArrowEquiv_spec (D : Bivector F) (E : Bivector G) (hd : D.Poisson) (he : E.Poisson)
    (m : {g : PGLN (n+1) A // g • poissonPoint hN F D hd = poissonPoint hN G E he}) :
    ∃ g : Change (n+1) A, Matrix.ProjGenLinGroup.mk g.1 = m.val ∧
      Induces (poissonArrowEquiv hN F G D E hd he m).val g :=
  actionEquiv_spec hN (X := representative hN F D) (Y := representative hN G E)
    ⟨m.val,congrArg Subtype.val m.property⟩

end NcCubic.Paper.Moving
