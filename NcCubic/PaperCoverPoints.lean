/- Functor of points of a degree-one projective chart, for arbitrary test schemes. -/
module

public import NcCubic.PaperCoverProjection

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization DegreeOneChart
open Stacks.AlgebraicGeometry.ProjShared (mapDomain)
open Stacks.AlgebraicGeometry.ProjTwistChain (mapAwayHom)

variable {R S : Type} [CommRing R] [CommRing S] {T : Scheme.{0}}

/-- The affine adjunction in terms of concrete ring maps. -/
def affinePoint : (R →+* Γ(T, ⊤)) ≃ (T ⟶ Spec (CommRingCat.of R)) where
  toFun a := (ΓSpec.adjunction.homEquiv T (op (CommRingCat.of R))) (CommRingCat.ofHom a).op
  invFun g := ((ΓSpec.adjunction.homEquiv T (op (CommRingCat.of R))).symm g).unop.hom
  left_inv a := by
    exact congrArg (fun g => g.unop.hom) ((ΓSpec.adjunction.homEquiv T (op (CommRingCat.of R))).symm_apply_apply (CommRingCat.ofHom a).op)
  right_inv g := (ΓSpec.adjunction.homEquiv T (op (CommRingCat.of R))).apply_symm_apply g

theorem affinePoint_map (a : S →+* Γ(T, ⊤)) (f : R →+* S) :
    affinePoint a ≫ Spec.map (CommRingCat.ofHom f) = affinePoint (a.comp f) :=
  (ΓSpec.adjunction.homEquiv_naturality_right (CommRingCat.ofHom a).op
    (CommRingCat.ofHom f).op).symm

variable {σ τ : Type} [SetLike σ R] [AddSubgroupClass σ R] [SetLike τ S] [AddSubgroupClass τ S]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    {s : R} (hs : s ∈ 𝒜 1) (a : R →+* Γ(T, ⊤)) (ha : a s = 1)

def sliceMap : Away 𝒜 s →+* Γ(T, ⊤) :=
  (Ideal.Quotient.lift (Ideal.span {s - 1}) a
    (by
      intro r hr
      obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hr
      simp [ha])).comp
      (chartEquiv 𝒜 hs).toRingHom

theorem sliceMap_dehom (r : R) : sliceMap hs a ha (dehom 𝒜 hs r) = a r := by
  rw [sliceMap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    chartEquiv_dehom, Ideal.Quotient.lift_mk]

def chartPoint : T ⟶ AlgebraicGeometry.Proj 𝒜 :=
  affinePoint (sliceMap hs a ha) ≫ Proj.awayι 𝒜 s hs Nat.one_pos

theorem chartPoint_inj (b : R →+* Γ(T, ⊤)) (hb : b s = 1)
    (he : chartPoint hs a ha = chartPoint hs b hb) : a = b := by
  rw [chartPoint, chartPoint, cancel_mono] at he
  have he' := affinePoint.injective he
  ext r
  rw [← sliceMap_dehom hs a ha r, ← sliceMap_dehom hs b hb r, he']

theorem chartPoint_mem (t : T) : chartPoint hs a ha t ∈ Proj.basicOpen 𝒜 s := by
  rw [chartPoint, ← Proj.basicOpenIsoSpec_inv_ι, ← Category.assoc, Scheme.Hom.comp_apply]
  exact ((affinePoint (sliceMap hs a ha) ≫ (Proj.basicOpenIsoSpec 𝒜 s hs Nat.one_pos).inv) t).2

theorem exists_chartPoint (g : T ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : ∀ t, g t ∈ Proj.basicOpen 𝒜 s) :
    ∃ (a : R →+* Γ(T, ⊤)) (ha : a s = 1), chartPoint hs a ha = g := by
  have hm : Set.range g ⊆ Set.range (Proj.basicOpen 𝒜 s).ι := by
    rw [Scheme.Opens.range_ι, Set.range_subset_iff]
    exact hg
  let l := IsOpenImmersion.lift (Proj.basicOpen 𝒜 s).ι g hm
  let e := Proj.basicOpenIsoSpec 𝒜 s hs Nat.one_pos
  obtain ⟨φ,hφ⟩ := affinePoint.surjective (l ≫ e.hom)
  let a := φ.comp (dehom 𝒜 hs)
  have ha : a s = 1 := by simp [a, dehom_self]
  have he : sliceMap hs a ha = φ := by
    ext x
    obtain ⟨r,rfl⟩ := dehom_surjective 𝒜 hs x
    exact sliceMap_dehom hs a ha r
  refine ⟨a,ha,?_⟩
  rw [chartPoint, he, hφ, ← Proj.basicOpenIsoSpec_inv_ι, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact IsOpenImmersion.lift_fac _ _ _

theorem awayι_projMap (f : 𝒜 →+*ᵍ ℬ) (h : mapDomain 𝒜 ℬ f = ⊤) :
    Proj.awayι ℬ (f s) (GradedRingHom.map_mem f hs) Nat.one_pos ≫ projMap f h =
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι 𝒜 s hs Nat.one_pos := by
  rw [← Proj.basicOpenIsoSpec_inv_ι, Category.assoc, projMap_chart f h hs, mapAwayHom,
    ← Proj.basicOpenIsoSpec_hom ℬ (f s) (GradedRingHom.map_mem f hs) Nat.one_pos,
    Iso.inv_hom_id_assoc]

theorem chartPoint_map (f : 𝒜 →+*ᵍ ℬ) (h : mapDomain 𝒜 ℬ f = ⊤)
    (b : S →+* Γ(T, ⊤)) (hb : b (f s) = 1) :
    chartPoint (GradedRingHom.map_mem f hs) b hb ≫ projMap f h =
      chartPoint hs (b.comp (f : R →+* S)) (show (b.comp (f : R →+* S)) s = 1 from hb) := by
  let hs' := GradedRingHom.map_mem f hs
  have he : (sliceMap hs' b hb).comp (Away.map f s) = sliceMap hs (b.comp (f : R →+* S)) (show (b.comp (f : R →+* S)) s = 1 from hb) := by
    ext x
    obtain ⟨r,rfl⟩ := dehom_surjective 𝒜 hs x
    rw [RingHom.comp_apply, dehom_natural, sliceMap_dehom, sliceMap_dehom]
    rfl
  rw [chartPoint, chartPoint, Category.assoc]
  erw [awayι_projMap hs f h]
  rw [← Category.assoc, affinePoint_map, he]

theorem chartPoint_comp_iff (f : 𝒜 →+*ᵍ ℬ) (h : mapDomain 𝒜 ℬ f = ⊤)
    {t : S} (ht : t ∈ ℬ 1) (b : S →+* Γ(T, ⊤)) (hb : b t = 1)
    (he : f s = t) :
    chartPoint ht b hb ≫ projMap f h = chartPoint hs a ha ↔ b.comp (f : R →+* S) = a := by
  subst t
  have hmap := chartPoint_map hs f h b hb
  constructor
  · intro h'
    exact chartPoint_inj hs _ _ a ha (hmap.symm.trans h')
  · intro h'
    subst a
    exact hmap

include hs in
theorem projMap_mem_of_comp (f : 𝒜 →+*ᵍ ℬ) (h : mapDomain 𝒜 ℬ f = ⊤)
    {g : T ⟶ AlgebraicGeometry.Proj 𝒜} {b : T ⟶ AlgebraicGeometry.Proj ℬ}
    (hc : b ≫ projMap f h = g) (hg : ∀ t, g t ∈ Proj.basicOpen 𝒜 s) :
    ∀ t, b t ∈ Proj.basicOpen ℬ (f s) := by
  intro t
  rw [← projMap_preimage f h hs, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hc]
  exact hg t

section Composite
variable {D υ : Type} [CommRing D] [SetLike υ D] [AddSubgroupClass υ D]
    {𝒞 : ℕ → υ} [GradedRing 𝒞]
    (p : 𝒜 →+*ᵍ ℬ) (q : 𝒜 →+*ᵍ 𝒞) (r : ℬ →+*ᵍ 𝒞)
    (hp : mapDomain _ _ p = ⊤) (hq : mapDomain _ _ q = ⊤) (hr : mapDomain _ _ r = ⊤)

include hs in
theorem projMap_comp_local (he : r.comp p = q) (g : T ⟶ AlgebraicGeometry.Proj 𝒞)
    (hg : ∀ t, g t ∈ Proj.basicOpen 𝒞 (q s)) :
    g ≫ projMap r hr ≫ projMap p hp = g ≫ projMap q hq := by
  subst q
  obtain ⟨a,ha,rfl⟩ := exists_chartPoint (GradedRingHom.map_mem (r.comp p) hs) g hg
  have hrp := chartPoint_map (GradedRingHom.map_mem p hs) r hr a ha
  have hpp := chartPoint_map hs p hp (a.comp (r : S →+* D)) ha
  have hqp := chartPoint_map hs (r.comp p) hq a ha
  rw [← Category.assoc]
  exact (congrArg (fun m => m ≫ projMap p hp) hrp).trans (hpp.trans hqp.symm)

theorem projMap_comp (he : r.comp p = q) {J : Type*} (x : J → R) (hx : ∀ i, x i ∈ 𝒜 1)
    (hc : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤) :
    projMap r hr ≫ projMap p hp = projMap q hq := by
  let V := fun i => projMap q hq ⁻¹ᵁ Proj.basicOpen 𝒜 (x i)
  have hV : iSup V = ⊤ := by
    rw [show iSup V = _ from ((projMap q hq).preimage_iSup
      (fun i => Proj.basicOpen 𝒜 (x i))).symm, hc, Scheme.Hom.preimage_top]
  let 𝒰 := (AlgebraicGeometry.Proj 𝒞).openCoverOfIsOpenCover V hV
  apply 𝒰.hom_ext
  intro j
  apply projMap_comp_local (hx j) p q r hp hq hr he
  intro t
  rw [← projMap_preimage q hq (hx j)]
  exact t.2

end Composite

end NcCubic.Paper.CriticalCover
