/- Identify the topology of the quotient from an open atlas whose
fibres are the pairs seen by the relation scheme. -/
module
public import NcCubic.StackQuotientRealization

@[expose] public noncomputable section
namespace NcCubic.Paper.StackQuotient
open AlgebraicGeometry CategoryTheory Stacks.Groupoids Topology
variable {S : Scheme.{0}} {C : BigFppfSite.{0}} {G : GroupoidScheme S}
  {Y : Type*} [TopologicalSpace Y]

structure Chart (G : GroupoidScheme S) (q : G.objects.left → Y) : Prop where
  continuous : Continuous q
  openMap : IsOpenMap q
  onto : Function.Surjective q
  fibres : ∀ x y, q x = q y ↔ ∃ z : G.arrows.left, G.source.left z = x ∧ G.target.left z = y

namespace Chart
variable {q : G.objects.left → Y} (h : Chart G q)
include h

theorem quotient : IsQuotientMap q := h.openMap.isQuotientMap h.continuous h.onto

theorem fibres_iff (x y : G.objects.left) : q x = q y ↔ proj G x = proj G y :=
  (h.fibres x y).trans (proj_eq G x y).symm

def descend : Orbit G → Y :=
  Quotient.lift q (fun x y hxy => (h.fibres x y).mpr hxy)

theorem descend_proj (x : G.objects.left) : h.descend (proj G x) = q x := rfl

theorem bijective : Function.Bijective h.descend := by
  constructor
  · intro u v
    obtain ⟨x,rfl⟩ := surjective_proj G u
    obtain ⟨y,rfl⟩ := surjective_proj G v
    exact (h.fibres_iff x y).mp
  · intro y
    obtain ⟨x,rfl⟩ := h.onto y
    exact ⟨proj G x,rfl⟩

theorem open_descend : IsOpenMap h.descend := by
  intro U hU
  have e : h.descend '' U = q '' (proj G ⁻¹' U) := by
    change _ = (h.descend ∘ proj G) '' _
    rw [Set.image_comp, Set.image_preimage_eq _ (surjective_proj G)]
  rw [e]
  exact h.openMap _ (hU.preimage (continuous_proj G))

def homeo : Orbit G ≃ₜ Y :=
  (Equiv.ofBijective _ h.bijective).toHomeomorphOfContinuousOpen
    ((quotient_proj G).continuous_iff.mpr h.continuous) h.open_descend

theorem homeo_proj (x : G.objects.left) : h.homeo (proj G x) = q x := rfl

theorem unique (e : Orbit G ≃ₜ Y) (he : ∀ x, e (proj G x) = q x) : e = h.homeo := by
  ext y
  obtain ⟨x,rfl⟩ := surjective_proj G y
  exact he x

end Chart

attribute [local instance] Space.pointTopology

theorem Suitable.chart (h : Suitable C G) (q : h.Obj → Y)
    (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (he : ∀ x y, q x = q y ↔ ∃ z : h.Arr, h.src z = x ∧ h.tgt z = y) :
    Chart G (q ∘ h.objHomeo.symm) where
  continuous := hc.comp h.objHomeo.symm.continuous
  openMap := ho.comp h.objHomeo.symm.isOpenMap
  onto := hs.comp h.objHomeo.symm.surjective
  fibres x y := by
    rw [Function.comp_apply, Function.comp_apply, he, ← h.proj_eq_iff]
    change proj G (h.objHomeo (h.objHomeo.symm x)) =
      proj G (h.objHomeo (h.objHomeo.symm y)) ↔ _
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, proj_eq]

end NcCubic.Paper.StackQuotient
