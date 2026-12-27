/- Tangent vectors to a split cubic at a field-valued point of an
adapted chart. The maps are derivations on the actual section ring.
The normalized affine slice has precisely two defining relations. -/
module
public import NcCubic.PaperEllipticOriginalOrder
public import NcCubic.PaperSplitSingular

@[expose] public noncomputable section
namespace NcCubic.Paper.Split.Original
open AlgebraicGeometry CategoryTheory MvPolynomial
open Degeneracy (space chart normalize differential differential_apply differential_X fiberTangent)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Z : Scheme} (r : Z ⟶ space 2 0) [IsClosedImmersion r]
    {g : Forms} (hg : FixedSmooth g) (hr : r.ker = H hg)
    (u : Coord) {R : Type} [Field R] (ψ : A r u →+* R)

include hr in
theorem value_ker :
    RingHom.ker (value r u) = Ideal.span {equation g} ⊔ Ideal.span {X u - 1} := by
  rw [value,← RingHom.comap_ker,restrict_ker r hg hr,← cubic_ker,chart_image,
    Ideal.comap_map_of_surjective' _ (Singular.normalization u).1,(Singular.normalization u).2]
  rfl

omit [IsClosedImmersion r] in
theorem value_self : value r u (X u) = 1 := by
  rw [value,Degeneracy.normalize,RingHom.comp_apply,RingHom.comp_apply,
    DegreeOneChart.dehom_self _ (isHomogeneous_X ℂ u),map_one,map_one]

include hr in
theorem value_equation : value r u (equation g) = 0 := by
  rw [← RingHom.mem_ker,value_ker r hg hr]
  apply (show Ideal.span {equation g} ≤ _ from le_sup_left)
  exact Ideal.mem_span_singleton_self _

/-- The unbundled laws of a complex derivation with values in the
field at the point ψ. Constants are evaluated by the coordinate map. -/
structure AtPoint (d : A r u → R) : Prop where
  constant : ∀ c : ℂ, d (value r u (C c)) = 0
  add : ∀ x y, d (x+y) = d x + d y
  leibniz : ∀ x y, d (x*y) = d x * ψ y + ψ x * d y

variable {r u ψ}

section Polynomial
variable (φ : S →+* R) (v : Coord → R)

theorem diff_add (p q : S) :
    differential φ (p+q) v = differential φ p v + differential φ q v := by
  simp only [differential_apply,map_add,mul_add,Finset.sum_add_distrib]

theorem diff_mul (p q : S) :
    differential φ (p*q) v = differential φ p v * φ q + φ p * differential φ q v := by
  simp only [differential_apply,pderiv_mul,map_add,map_mul,mul_add,
    Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem diff_sub (p q : S) :
    differential φ (p-q) v = differential φ p v - differential φ q v := by
  simp only [differential_apply,map_sub,mul_sub,Finset.sum_sub_distrib]

theorem diff_C (c : ℂ) : differential φ (C c) v = 0 := by
  simp [differential_apply]

end Polynomial

variable {d : A r u → R}

omit [IsClosedImmersion r] in
theorem AtPoint.chain (hd : AtPoint r u ψ d) (p : S) :
    d (value r u p) = differential (ψ.comp (value r u)) p (fun i => d (value r u (X i))) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [hd.constant,diff_C]
  | add p q hp hq => rw [map_add,hd.add,hp,hq,diff_add]
  | mul_X p i hp =>
    rw [map_mul,hd.leibniz,hp,diff_mul,differential_X]
    rfl

include hr in
theorem tangent (hd : AtPoint r u ψ d) :
    (fun i => d (value r u (X i))) ∈ fiberTangent (ψ.comp (value r u)) u (equation g) := by
  have hc : d 1 = 0 := by simpa using hd.constant 1
  have hz : d 0 = 0 := by simpa using hd.constant 0
  constructor
  · exact (congrArg d (value_self r u)).trans hc
  · change differential _ _ _ = 0
    rw [← hd.chain,value_equation r hg hr,hz]

include hr in
theorem descends (v : Coord → R)
    (hv : v ∈ fiberTangent (ψ.comp (value r u)) u (equation g)) :
    ∃ d, AtPoint r u ψ d ∧ ∀ p, d (value r u p) = differential (ψ.comp (value r u)) p v := by
  let φ := ψ.comp (value r u)
  have hz (p : S) (hp : p ∈ RingHom.ker (value r u)) : differential φ p v = 0 := by
    rw [value_ker r hg hr] at hp
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hy
    have he : φ (equation g) = 0 := by rw [show φ = ψ.comp (value r u) from rfl,RingHom.comp_apply,
        value_equation r hg hr,map_zero]
    have hu : φ (X u) = 1 := by rw [show φ = ψ.comp (value r u) from rfl,RingHom.comp_apply,value_self,map_one]
    have hf : differential φ (equation g) v = 0 := hv.2
    have ht : differential φ (X u) v = 0 := by rw [differential_X]; exact hv.1
    have h1 : differential φ 1 v = 0 := by simpa using diff_C φ v 1
    rw [diff_add,diff_mul,diff_mul,diff_sub,ht,h1,hf,he,map_sub,map_one,hu]
    ring
  choose f hf using value_surjective r u
  let d := fun x => differential φ (f x) v
  have hd (p : S) : d (value r u p) = differential φ p v := by
    apply sub_eq_zero.mp
    unfold d
    rw [← diff_sub]
    exact hz _ (by rw [RingHom.mem_ker,map_sub,hf,sub_self])
  refine ⟨d,⟨fun c => (hd (C c)).trans (diff_C _ _ _),?_,?_⟩,hd⟩
  · intro x y
    obtain ⟨p,rfl⟩ := value_surjective r u x
    obtain ⟨q,rfl⟩ := value_surjective r u y
    rw [← map_add,hd,hd,hd,diff_add]
  · intro x y
    obtain ⟨p,rfl⟩ := value_surjective r u x
    obtain ⟨q,rfl⟩ := value_surjective r u y
    rw [← map_mul,hd,hd,hd,diff_mul]
    rfl

omit [IsClosedImmersion r] in
theorem atPoint_iff :
    letI : Algebra ℂ (A r u) := ((value r u).comp C).toAlgebra
    letI : Algebra (A r u) R := ψ.toAlgebra
    letI : Algebra ℂ R := ((ψ.comp (value r u)).comp C).toAlgebra
    AtPoint r u ψ d ↔ ∃ D : Derivation ℂ (A r u) R, ∀ x, D x = d x := by
  let : Algebra ℂ (A r u) := ((value r u).comp C).toAlgebra
  let : Algebra (A r u) R := ψ.toAlgebra
  let : Algebra ℂ R := ((ψ.comp (value r u)).comp C).toAlgebra
  constructor
  · intro hd
    let L : A r u →ₗ[ℂ] R := {
      toFun := d
      map_add' := hd.add
      map_smul' := by
        intro c x
        change d (value r u (C c) * x) = ψ (value r u (C c)) * d x
        rw [hd.leibniz,hd.constant,zero_mul,zero_add] }
    refine ⟨⟨L,?_,?_⟩,fun _ => rfl⟩
    · change d 1 = 0
      simpa using hd.constant 1
    · intro x y
      change d (x*y) = ψ x * d y + ψ y * d x
      rw [hd.leibniz,add_comm,mul_comm (d x)]
  · rintro ⟨D,hD⟩
    refine ⟨fun c => ?_,fun x y => ?_,fun x y => ?_⟩
    · rw [← hD]
      exact D.map_algebraMap c
    · rw [← hD,← hD,← hD,map_add]
    · rw [← hD,← hD,← hD,D.leibniz]
      change ψ x * D y + ψ y * D x = D x * ψ y + ψ x * D y
      rw [add_comm,mul_comm (D x)]

include hr in
theorem determines {s t : Fin 2} {a w b : Fin 3}
    (hf : Frame g (ψ.comp (value r u)) s t a w b) (hu : u = Join.slot s a)
    (hd : AtPoint r u ψ d) (hz : ∀ i, d (value r u (X (retained s t w i))) = 0) : d = 0 := by
  subst u
  have hv := hf.determines _ (tangent hg hr hd) hz
  funext x
  obtain ⟨p,rfl⟩ := value_surjective r _ x
  rw [hd.chain,hv,map_zero,Pi.zero_apply]

end NcCubic.Paper.Split.Original
