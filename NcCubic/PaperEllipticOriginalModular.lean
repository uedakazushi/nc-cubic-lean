/- Divergence of the given bivector on the given scheme. On every
adapted affine open, at any field-valued zero, the four actual
coordinate ratios are a full tangent coordinate system. Every choice
of density gives a nonzero component of the modular field. -/
module
public import NcCubic.PaperEllipticOriginalZero

@[expose] public noncomputable section
namespace NcCubic.Paper.Split.Original
open AlgebraicGeometry CategoryTheory MvPolynomial Geometry
open Degeneracy (space chart differential_X)
open Bondal (powerIdeal RatioTable)
open ResidualZero (FixedSmooth)
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Z Y : Scheme} {p : Z ⟶ Y} (r : Z ⟶ space 2 0) [IsClosedImmersion r]
    (π : AlgebraicBivector p) {g : Forms} (hg : FixedSmooth g) (hr : r.ker = H hg)
    (u : Coord) {R : Type} [Field R] (ψ : A r u →+* R)

def divergence (c : Labels → A r u) (δ : Labels → A r u → R) (dlog : Labels → R) (j : Labels) :=
  ∑ i, let e := (algebraicBivectorBracket p π).bracket _ (c i) (c j)
       δ i e + dlog i * ψ e

def Coordinates (c : Labels → A r u) : Prop :=
  ∀ v : Labels → R, ∃! d, AtPoint r u ψ d ∧ ∀ i, d (c i) = v i

omit [IsClosedImmersion r] in
theorem coordinates_of_dual (c : Labels → A r u)
    (δ : Labels → A r u → R) (hδ : ∀ i, AtPoint r u ψ (δ i))
    (hc : ∀ i j, δ i (c j) = if j = i then 1 else 0)
    (he : ∀ d, AtPoint r u ψ d → (∀ i, d (c i) = 0) → d = 0) : Coordinates r u ψ c := by
  intro v
  let d := fun x => ∑ i, v i * δ i x
  have hd : AtPoint r u ψ d := by
    refine ⟨fun a => ?_,fun x y => ?_,fun x y => ?_⟩
    · exact Finset.sum_eq_zero fun i _ => by rw [(hδ i).constant,mul_zero]
    · simp only [d,fun i => (hδ i).add x y,mul_add,Finset.sum_add_distrib]
    · simp only [d,fun i => (hδ i).leibniz x y,Finset.sum_mul,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hv (j : Labels) : d (c j) = v j := by
    rw [show d (c j) = ∑ i, v i * δ i (c j) from rfl,Finset.sum_eq_single j]
    · rw [hc,ite_eq_left rfl,mul_one]
    · intro i _ h; rw [hc,ite_eq_right h.symm,mul_zero]
    · simp
  refine ⟨d,⟨hd,hv⟩,?_⟩
  rintro e ⟨h,h'⟩
  apply sub_eq_zero.mp
  apply he
  · refine ⟨fun a => ?_,fun x y => ?_,fun x y => ?_⟩
    · rw [Pi.sub_apply,h.constant,hd.constant,sub_self]
    · simp only [Pi.sub_apply,h.add,hd.add]
      ring
    · simp only [Pi.sub_apply,h.leibniz,hd.leibniz]
      ring
  · intro i
    rw [Pi.sub_apply,h',hv,sub_self]

def NonzeroModular : Prop :=
  ∀ (u : Coord) {R : Type} [Field R] (ψ : A r u →+* R),
    (powerIdeal π 0).ideal (openAt r u) ≤ RingHom.ker ψ →
    (∀ x y, ψ ((algebraicBivectorBracket p π).bracket (openAt r u).1 x y) = 0) ∧
    ∃ s t a w b, u = slot s a ∧ Frame g (ψ.comp (value r u)) s t a w b ∧
    let c := fun i => value r u (X (retained s t w i))
    Coordinates r u ψ c ∧
    ∃ δ : Labels → A r u → R, (∀ i, AtPoint r u ψ (δ i)) ∧
      (∀ i j, δ i (c j) = if j = i then 1 else 0) ∧
      ∀ dlog, divergence r π u ψ c δ dlog (.inl ()) =
        -3 * ψ (value r u (bracket g (slot s a) (slot s w))) ∧
        divergence r π u ψ c δ dlog ≠ 0

include hr in
theorem nonzeroModular (ht : RatioTable r π (potentials g))
    (hz : ((powerIdeal π 0).subschemeι ≫ r).ker = rankIdeal hg 0) :
    NonzeroModular r π (g := g) := by
  intro u R _ ψ hx
  let φ := ψ.comp (value r u)
  have h2 : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2 : ℂ) ≠ 0 by norm_num)).map (φ.comp C)
  refine ⟨(bracket_zero π (openAt r u) ψ h2.ne_zero).mp hx,?_⟩
  obtain ⟨s,hs⟩ := on_axis π r hg hr hz ψ hx
  have hu : φ (X u) = 1 := by rw [show φ = ψ.comp (value r u) from rfl,
    RingHom.comp_apply,value_self,map_one]
  obtain ⟨t,a,w,b,ha,hf⟩ := frame hg φ s u hu hs
  subst u
  let c := fun i => value r (slot s a) (X (retained s t w i))
  choose δ hδ hd using fun i => descends (r := r) (u := slot s a) (ψ := ψ) hg hr _ (hf.tangent i)
  have hc (i j) : δ i (c j) = if j = i then 1 else 0 := by
    unfold c
    rw [hd,differential_X]
    exact hf.dual i j
  refine ⟨s,t,a,w,b,rfl,hf,coordinates_of_dual r _ ψ c δ hδ hc
    (fun _ => determines hg hr hf rfl),δ,hδ,hc,?_⟩
  intro dlog
  have he : divergence r π _ ψ c δ dlog = modular g φ s t a w b dlog := by
    funext j
    apply Finset.sum_congr rfl
    intro i _
    have heij : (algebraicBivectorBracket p π).bracket _ (c i) (c j) =
        value r (slot s a) (ratio g (slot s a) (retained s t w i) (retained s t w j)) :=
      (ht (slot s a)).2 _ _
    dsimp only
    rw [heij,hd,derivAt_tangent]
    rfl
  rw [he]
  exact ⟨hf.modular_w dlog,hf.modular_ne dlog⟩

end NcCubic.Paper.Split.Original
