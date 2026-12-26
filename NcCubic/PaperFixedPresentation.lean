/- An affine presentation of the isomorphism functor on a projective
matrix chart. We use all coefficients so no reducedness assumption is
made at any stage. -/
module
public import NcCubic.PaperFixedCoordinates

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut.Slice
open Family MvPolynomial
variable {N : ℕ} {S A B : Type*} [CommRing S] [CommRing A] [CommRing B]
  [Algebra ℂ S] (F E : Equation N S) (L : Functional N)

abbrev Poly (N : ℕ) (S : Type*) [CommRing S] := MvPolynomial (Vars N) S

def equations : Relations N → Poly N S :=
  relation (map (algebraMap S (Poly N S)) F.form) (map (algebraMap S (Poly N S)) E.form)
    L X

def ideal : Ideal (Poly N S) := Ideal.span (Set.range (equations F E L))
abbrev CoordinateRing := Poly N S ⧸ ideal F E L

theorem finiteType : Algebra.FiniteType S (CoordinateRing F E L) :=
  Algebra.FiniteType.quotient _ _

abbrev projection := Ideal.Quotient.mkₐ S (ideal F E L)
abbrev generator (i : Vars N) := projection F E L (X i)

variable [Algebra S A] [Algebra ℂ A] [IsScalarTower ℂ S A]

abbrev Points (A : Type*) [CommRing A] [Algebra S A] [Algebra ℂ A] :=
  Isom (F.base (algebraMap S A)) (E.base (algebraMap S A)) L

theorem evaluate (f : Poly N S →ₐ[S] A) (i : Relations N) :
    f (equations F E L i) = relation (map (algebraMap S A) F.form)
      (map (algebraMap S A) E.form) L (f ∘ X) i := by
  have he : (f.restrictScalars ℂ).toRingHom.comp (algebraMap S (Poly N S)) =
      algebraMap S A := RingHom.ext f.commutes
  have h := relation_base (f.restrictScalars ℂ) (map (algebraMap S (Poly N S)) F.form)
    (map (algebraMap S (Poly N S)) E.form) L X i
  rw [map_map,map_map,he] at h
  exact h.symm

theorem exists_point (f : CoordinateRing F E L →ₐ[S] A) :
    ∃ g : Points F E L A, coords g.val = f ∘ generator F E L := by
  apply isom_of_rel
  intro d
  refine (evaluate F E L (f.comp (projection F E L)) d).symm.trans ?_
  rw [AlgHom.comp_apply]
  have h : projection F E L (equations F E L d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
  rw [h,map_zero]

def point (f : CoordinateRing F E L →ₐ[S] A) : Points F E L A :=
  (exists_point F E L f).choose

theorem point_coords (f : CoordinateRing F E L →ₐ[S] A) :
    coords (point F E L f).val = f ∘ generator F E L :=
  (exists_point F E L f).choose_spec

omit [Algebra ℂ A] [IsScalarTower ℂ S A] in
theorem hom_ext {f g : CoordinateRing F E L →ₐ[S] A}
    (he : f ∘ generator F E L = g ∘ generator F E L) : f = g :=
  Ideal.Quotient.algHom_ext S (MvPolynomial.algHom_ext fun i => congrFun he i)

theorem kills (g : Points F E L A) :
    ideal F E L ≤ RingHom.ker (aeval (R := S) (coords g.val)).toRingHom := by
  rw [ideal,Ideal.span_le]
  rintro _ ⟨d,rfl⟩
  change aeval (R := S) (coords g.val) (equations F E L d) = 0
  rw [evaluate,show aeval (R := S) (coords g.val) ∘ X = coords g.val by
    funext i; exact aeval_X _ _]
  exact coords_rel _ _ _ g d

def param (g : Points F E L A) : CoordinateRing F E L →ₐ[S] A :=
  Ideal.Quotient.liftₐ (ideal F E L) (aeval (coords g.val)) fun _ hx => kills F E L g hx

theorem param_coords (g : Points F E L A) :
    param F E L g ∘ generator F E L = coords g.val := by
  funext i
  exact aeval_X _ _

def pointsEquiv : (CoordinateRing F E L →ₐ[S] A) ≃ Points F E L A where
  toFun := point F E L
  invFun := param F E L
  left_inv f := hom_ext F E L ((param_coords F E L _).trans (point_coords F E L f))
  right_inv g := Subtype.ext (coords_injective
    ((point_coords F E L _).trans (param_coords F E L g)))

variable [Algebra S B] [Algebra ℂ B] [IsScalarTower ℂ S B]

theorem point_comp (f : CoordinateRing F E L →ₐ[S] A) (h : A →ₐ[S] B) :
    (point F E L (h.comp f)).val = Change.base h.toRingHom (point F E L f).val := by
  apply coords_injective
  rw [point_coords,coords_base,point_coords]
  rfl

end NcCubic.Paper.ProjectiveAut.Slice
