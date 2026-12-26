/- Projection onto the ith coordinate trivializes the tuple sheaf on
D(qᵢ) for any parallel tuple q. Trivial Picard group gives a single
generator of its global sections. -/
module
public import NcCubic.PolarSheafSections

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {A ι : Type} [CommRing A] {X : Scheme.{0}} (t : A →+* Γ(X,⊤))

theorem scalar_unit {U : X.Opens} {a : A} (h : U ≤ X.basicOpen (t a)) :
    IsUnit (scalar t U a) := by
  rw [← scalar_map t (homOfLE h)]
  exact (X.presheaf.map (homOfLE h).op).hom.isUnit_map
    (X.toRingedSpace.isUnit_res_basicOpen (t a))

variable (p : ι → A)

def projection (U : X.Opens) (i : ι) : tuples t p U →ₗ[Γ(X,U)] Γ(X,U) :=
  (LinearMap.proj i).comp (tuples t p U).subtype

variable [IsDomain A] {p} (hp : p ≠ 0)

include hp in
theorem tuple_of_parallel {q : ι → A} (hq : Parallel p q) (U : X.Opens) :
    scalar t U ∘ q ∈ tuples t p U :=
  fun _ h => (Parallel.trans hp h.symm hq).map _

include hp in
theorem projection_bijective {q : ι → A} (hq : Parallel p q)
    (U : X.Opens) (i : ι) (h : U ≤ X.basicOpen (t (q i))) :
    Function.Bijective (projection t p U i) := by
  have hi := scalar_unit t h
  constructor
  · intro v w he
    change v.val i = w.val i at he
    apply Subtype.ext
    funext j
    apply hi.mul_right_inj.mp
    exact (v.property q hq i j).trans
      ((congrArg (· * scalar t U (q j)) he).trans (w.property q hq i j).symm)
  · intro a
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp hi
    refine ⟨(a*b) • (⟨_,tuple_of_parallel t hp hq U⟩ : tuples t p U),?_⟩
    change a * b * scalar t U (q i) = a
    rw [mul_assoc,hb,mul_one]

def trivialization (hp : p ≠ 0) {q : ι → A} (hq : Parallel p q) (i : ι) :
    Stacks.SheafDescent.Trivialization X.presheaf (sheaf t p).val (X.basicOpen (t (q i))) where
  θ U h := LinearEquiv.ofBijective (projection t p U i) (projection_bijective t hp hq U i h.le)
  θ_naturality _ _ _ := rfl

def Covers (t : A →+* Γ(X,⊤)) (p : ι → A) : Prop :=
  ∀ x : X, ∃ q : ι → A, Parallel p q ∧ ∃ i, x ∈ X.basicOpen (t (q i))

include hp in
theorem invertible (hc : Covers t p) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (sheaf t p) := by
  choose q hq i hi using hc
  let V (x : X) := X.basicOpen (t (q x (i x)))
  have hV : (Opens.grothendieckTopology X).CoversTop V := by
    rw [Opens.coversTop_iff]
    exact top_le_iff.mp (fun x _ => Opens.mem_iSup.mpr ⟨x,hi x⟩)
  exact Stacks.SheafDescent.isInvertible_of_trivialization X.presheaf X.ringCatSheaf.2
    (sheaf t p) hV (fun x => trivialization t hp (hq x) (i x))

include hp in
theorem global_generator (hc : Covers t p) (hPic : Subsingleton X.picardGroup) :
    ∃ v : tuples t p ⊤, Function.Bijective (fun c : Γ(X,⊤) => c • v) := by
  obtain ⟨e⟩ := Stacks.PicardGroup.isTrivial_of_subsingleton (Y := X) hPic (sheaf t p)
    (invertible t hp hc)
  obtain ⟨s,hs⟩ := Stacks.SheafOfModules.exists_bijective_smul_of_iso_unit (sheaf t p) e
  exact ⟨s.eval (op ⊤),hs (op ⊤)⟩

end NcCubic.Paper.Polar
