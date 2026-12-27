/- Transport a rational map through a change of homogeneous coordinates,
retaining its specified domain and values. -/
module
public import NcCubic.PaperFibresRational

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted.Coordinates
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {X Y Z S : Scheme} (e : X ≅ Y) (p : X.PartialMap Z)

def transport : Y.PartialMap Z where
  domain := e.inv ⁻¹ᵁ p.domain
  dense_domain := p.dense_domain.preimage e.inv.isOpenEmbedding.isOpenMap
  hom := e.inv ∣_ p.domain ≫ p.hom

theorem transport_dominant (h : p.toRationalMap.IsDominant) :
    (transport e p).toRationalMap.IsDominant := by
  have := (Scheme.PartialMap.isDominant_toRationalMap_iff p).mp h
  rw [Scheme.PartialMap.isDominant_toRationalMap_iff]
  change IsDominant (e.inv ∣_ p.domain ≫ p.hom)
  infer_instance

theorem transport_over (a : Y ⟶ S) (b : Z ⟶ S)
    (h : p.hom ≫ b = p.domain.ι ≫ e.hom ≫ a) :
    let _ : Y.Over S := ⟨a⟩
    let _ : Z.Over S := ⟨b⟩
    (transport e p).toRationalMap.IsOver S := by
  intro _ _
  refine ⟨transport e p,Scheme.PartialMap.isOver_iff.mpr ?_,rfl⟩
  change ((e.inv ∣_ p.domain) ≫ p.hom) ≫ b = (e.inv ⁻¹ᵁ p.domain).ι ≫ a
  rw [Category.assoc,h,morphismRestrict_ι_assoc,Iso.inv_hom_id_assoc]

theorem transport_value (x : X) (z : Z) :
    (∃ h : e.hom x ∈ (transport e p).domain,
      (transport e p).hom ⟨e.hom x,h⟩ = z) ↔
    ∃ h : x ∈ p.domain, p.hom ⟨x,h⟩ = z := by
  have hx : e.inv (e.hom x) = x := by rw [← Scheme.Hom.comp_apply,e.hom_inv_id]; rfl
  have hd : e.hom x ∈ (transport e p).domain ↔ x ∈ p.domain := by
    change e.inv (e.hom x) ∈ p.domain ↔ _
    rw [hx]
  have hv (h : e.hom x ∈ (transport e p).domain) :
      (transport e p).hom ⟨e.hom x,h⟩ = p.hom ⟨x,hd.mp h⟩ := by
    apply congrArg p.hom
    apply Subtype.ext
    exact (morphismRestrict_base_coe e.inv p.domain ⟨e.hom x,h⟩).trans hx
  exact ⟨fun ⟨h,w⟩ => ⟨hd.mp h,(hv h).symm.trans w⟩,
    fun ⟨h,w⟩ => ⟨hd.mpr h,(hv (hd.mpr h)).trans w⟩⟩

end NcCubic.Paper.Fibres.Weighted.Coordinates
