/- Equality of scheme morphisms to Proj on two different standard
charts is precisely compatibility of the ratios, including over
nonreduced test rings. -/
module
public import NcCubic.PaperAutBase

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory MvPolynomial Family Geometry
open CanonicalHypersurface (embedding)
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
open CommRingCat (ofHom)
open DegreeOneChart (dehom dehom_of_mem dehom_self)
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

section
variable {A σ R : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} [CommRing R] (r : A →+* R)

def evalAway (hr : IsUnit (r f)) : Away 𝒜 f →+* R :=
  (IsLocalization.Away.lift f hr).comp (algebraMap (Away 𝒜 f) (Localization.Away f))

theorem evalAway_mk (hr : IsUnit (r f)) {m : ℕ} (hf : f ∈ 𝒜 m)
    (d : ℕ) (a : A) (ha : a ∈ 𝒜 (d • m)) :
    r f ^ d * evalAway 𝒜 r hr (Away.mk 𝒜 hf d a ha) = r a := by
  let l : Localization.Away f →+* R := IsLocalization.Away.lift f hr
  have hl (c : A) : l (algebraMap A (Localization.Away f) c) = r c :=
    IsLocalization.Away.lift_eq _ _ _
  rw [← map_pow,← hl,← hl]
  change l _ * l (Away.mk 𝒜 hf d a ha).val = _
  rw [← map_mul,mul_comm,Away.val_mk,Localization.mk_eq_mk',IsLocalization.mk'_spec]

theorem evalAway_mul (hr : IsUnit (r f)) (hs : IsUnit (r g)) (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {x : A} (hx : x = f * g) :
    (evalAway 𝒜 r (show IsUnit (r x) by rw [hx,map_mul]; exact hr.mul hs)).comp (awayMap 𝒜 hg hx)
      = evalAway 𝒜 r hr := by
  apply RingHom.ext
  intro u
  obtain ⟨d,a,ha,rfl⟩ := Away.mk_surjective 𝒜 hf u
  have h : IsUnit (r x) := by rw [hx,map_mul]; exact hr.mul hs
  apply (h.pow d).mul_left_cancel
  rw [RingHom.comp_apply,awayMap_mk,evalAway_mk,map_mul,map_pow]
  rw [show r x = r g * r f by rw [hx,map_mul,mul_comm],mul_pow,mul_assoc,evalAway_mk,mul_comm]

theorem evalAway_eq (hr : IsUnit (r f)) (hs : IsUnit (r g)) (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    Spec.map (ofHom (evalAway 𝒜 r hr)) ≫ Proj.awayι 𝒜 f hf Nat.one_pos =
    Spec.map (ofHom (evalAway 𝒜 r hs)) ≫ Proj.awayι 𝒜 g hg Nat.one_pos := by
  rw [← evalAway_mul 𝒜 r hr hs hf hg (x := f*g) rfl,
    ← evalAway_mul 𝒜 r hs hr hg hf (x := f*g) (mul_comm _ _),
    CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,
    Category.assoc,Category.assoc,Proj.SpecMap_awayMap_awayι,Proj.SpecMap_awayMap_awayι]

theorem evalAway_dehom (hf : f ∈ 𝒜 1) (a : Away 𝒜 f →+* R)
    (hr : IsUnit ((a.comp (dehom _ hf)) f)) :
    evalAway 𝒜 (a.comp (dehom _ hf)) hr = a := by
  apply RingHom.ext
  intro u
  obtain ⟨d,b,hb,rfl⟩ := Away.mk_surjective 𝒜 hf u
  have h := evalAway_mk 𝒜 _ hr hf d b hb
  rw [RingHom.comp_apply,dehom_self,map_one,one_pow,one_mul,RingHom.comp_apply,
    dehom_of_mem _ _ (n := d) (by simpa using hb)] at h
  exact h

theorem ratio_of_eq (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (a : Away 𝒜 f →+* R) (b : Away 𝒜 g →+* R)
    (h : Spec.map (ofHom a) ≫ Proj.awayι 𝒜 f hf Nat.one_pos =
      Spec.map (ofHom b) ≫ Proj.awayι 𝒜 g hg Nat.one_pos)
    {p : A} (hp : p ∈ 𝒜 1) :
    a (dehom 𝒜 hf p) = a (dehom 𝒜 hf g) * b (dehom 𝒜 hg p) := by
  let t := a.comp (dehom 𝒜 hf)
  have ht : IsUnit (t f) := by dsimp [t]; rw [dehom_self,map_one]; exact isUnit_one
  have hu : IsUnit (t g) := by
    have he : t g = a (Away.isLocalizationElem hf hg) := by
      dsimp [t]
      rw [dehom_of_mem _ _ hg]
      change a _ = a (Away.mk _ _ 1 (g^1) _)
      simp
    rw [he,← PrimeSpectrum.basicOpen_eq_top_iff_isUnit]
    change Spec.map (ofHom a) ⁻¹ᵁ PrimeSpectrum.basicOpen (Away.isLocalizationElem hf hg) = ⊤
    rw [← Proj.awayι_preimage_basicOpen 𝒜 hf Nat.one_pos hg Nat.one_pos]
    change (Spec.map (ofHom a) ≫ Proj.awayι 𝒜 f hf Nat.one_pos) ⁻¹ᵁ Proj.basicOpen 𝒜 g = ⊤
    rw [h,← Proj.opensRange_awayι 𝒜 g hg Nat.one_pos]
    change Spec.map (ofHom b) ⁻¹ᵁ (Proj.awayι 𝒜 g hg Nat.one_pos ⁻¹ᵁ (Proj.awayι 𝒜 g hg Nat.one_pos).opensRange) = ⊤
    rw [Scheme.Hom.preimage_opensRange,Scheme.Hom.preimage_top]
  have ht' := evalAway_eq 𝒜 t ht hu hf hg
  rw [evalAway_dehom,h,cancel_mono] at ht'
  have hb : b = evalAway 𝒜 t hu := congrArg (fun x => x.hom) (Spec.map_injective ht')
  rw [hb,dehom_of_mem _ hg hp]
  have hh := evalAway_mk 𝒜 t hu hg 1 p (by simpa using hp)
  rw [pow_one] at hh
  exact hh.symm

theorem awayι_scalar (u : Aˣ) (ψ : 𝒜 →+*ᵍ 𝒜)
    (hψ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ)
    (hu : ∀ d (x : A), x ∈ 𝒜 d → ψ x = (u : A)^d * x) (hf : f ∈ 𝒜 1) :
    Proj.awayι 𝒜 f hf Nat.one_pos ≫ Proj.map ψ hψ = Proj.awayι 𝒜 f hf Nat.one_pos := by
  let s := dehom 𝒜 hf
  have hs : IsUnit (s f) := by rw [dehom_self]; exact isUnit_one
  have hg : s (ψ f) = s u := by rw [hu 1 f hf,pow_one,map_mul,dehom_self,mul_one]
  have ht : IsUnit (s (ψ f)) := hg.symm ▸ u.isUnit.map s
  have h1 : evalAway 𝒜 s hs = RingHom.id _ := evalAway_dehom 𝒜 hf (RingHom.id _) hs
  have h2 : (evalAway 𝒜 s ht).comp (Away.map ψ f) = RingHom.id _ := by
    apply RingHom.ext
    intro x
    obtain ⟨d,a,ha,rfl⟩ := Away.mk_surjective 𝒜 hf x
    apply (ht.pow d).mul_left_cancel
    rw [RingHom.comp_apply,Away.map_mk,evalAway_mk,hu d a (by simpa using ha),
      map_mul,map_pow,hg,RingHom.id_apply]
    rw [show s a = _ from dehom_of_mem 𝒜 hf (n := d) (a := a) (by simpa using ha)]
  have h := evalAway_eq 𝒜 s hs ht hf (ψ.map_mem hf)
  rw [h1,show ofHom (RingHom.id (Away 𝒜 f)) = 𝟙 _ from rfl,Spec.map_id,Category.id_comp] at h
  rw [h,Category.assoc,Proj.awayι_comp_map,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,
    h2,show ofHom (RingHom.id (Away 𝒜 f)) = 𝟙 _ from rfl,Spec.map_id,Category.id_comp]
  exact h
end

open Equation (readChart readChart_homogeneous)

variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R] (F : Equation (n+1) A)

def onCone (r : Form (n+1) A →+* R) (hr : r F.form = 0) :
    (Form (n+1) A ⧸ F.coneIdeal.toIdeal) →+* R :=
  Ideal.Quotient.lift _ r (fun _ hx => RingHom.mem_ker.mp (by
    have he : F.coneIdeal.toIdeal ≤ RingHom.ker r := by
      change Ideal.span {F.form} ≤ _
      rw [Ideal.span_singleton_le_iff_mem]
      exact RingHom.mem_ker.mpr hr
    exact he hx))

theorem chartToCone (r : Form (n+1) A →+* R) (hr : r F.form = 0)
    (i : Fin (n+1)) (z : Rˣ) (hz : r (X i) = z) :
    (readChart r hr i z hz).comp (F.chart_equiv i).toRingHom =
      evalAway (quotientGrading F.coneIdeal) (onCone F r hr)
        (f := F.coordinate i) (show IsUnit (r (X i)) from hz.symm ▸ z.isUnit) := by
  apply RingHom.ext
  intro x
  obtain ⟨d,a,ha,rfl⟩ := Away.mk_surjective _ (F.coordinate_degree i) x
  have hu : IsUnit (onCone F r hr (F.coordinate i)) := show IsUnit (r (X i)) from hz.symm ▸ z.isUnit
  apply (hu.pow d).mul_left_cancel
  rw [evalAway_mk,RingHom.comp_apply,
    ← dehom_of_mem _ (F.coordinate_degree i) (n := d) (a := a) (by simpa using ha)]
  obtain ⟨p,hp,rfl⟩ := ha
  have hd : p.IsHomogeneous d := by simpa using hp
  change r (X i)^d * readChart r hr i z hz
    (F.chart_equiv i (dehom _ (F.coordinate_degree i) (Ideal.Quotient.mk _ p))) = r p
  rw [hz,F.chart_equiv_dehom,readChart_homogeneous _ _ _ _ _ hd]

theorem chartι_read (r : Form (n+1) A →+* R) (hr : r F.form = 0)
    (i j : Fin (n+1)) (z w : Rˣ) (hz : r (X i) = z) (hw : r (X j) = w) :
    Spec.map (ofHom (readChart r hr i z hz)) ≫ chartι F i =
    Spec.map (ofHom (readChart r hr j w hw)) ≫ chartι F j := by
  rw [chartι,chartι,← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,chartToCone,chartToCone]
  exact evalAway_eq _ _ _ _ _ _

theorem chartι_ratio (i j : Fin (n+1)) (a : F.Chart i →+* R) (b : F.Chart j →+* R)
    (h : Spec.map (ofHom a) ≫ chartι F i = Spec.map (ofHom b) ≫ chartι F j)
    (k : Fin (n+1)) :
    a (F.chart i (X k)) = a (F.chart i (X j)) * b (F.chart j (X k)) := by
  rw [chartι,chartι,← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp] at h
  have he := ratio_of_eq _ (F.coordinate_degree i) (F.coordinate_degree j) _ _ h (F.coordinate_degree k)
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    Equation.coordinate,F.chart_equiv_dehom] at he
  exact he

end NcCubic.Paper.SchemeAut
