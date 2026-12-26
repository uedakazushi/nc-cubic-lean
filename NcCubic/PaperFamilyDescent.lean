/- Quotient descent of the polynomial bilinear expression yields the
actual skew biderivation, on arbitrary elements of a chart algebra. -/
module
public import NcCubic.PaperFamilyBiderivation

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Biderivation
open MvPolynomial
variable {N : ℕ} {A : Type*} [CommRing A] {F : Equation N A} {i : Fin N}

theorem exists_of_entries (Q : Fin N → Fin N → F.Chart i)
    (hs : ∀ a b, Q b a = -Q a b)
    (hv : ∀ a, Q i a = 0)
    (ht : ∀ a, direction (F.chart i) (Q a) F.form = 0) :
    ∃ B : Biderivation F i, B.entry = Q := by
  choose repr hrepr using F.chart_surjective i
  let b := fun x y => pairing (F.chart i) Q (repr x) (repr y)
  have hh (p q q' : Form N A) (h : F.chart i q = F.chart i q') :
      pairing (F.chart i) Q p q = pairing (F.chart i) Q p q' := by
    have he : (fun a => direction (F.chart i) (Q a) q) =
        fun a => direction (F.chart i) (Q a) q' :=
      funext fun a => direction_descend (by rw [hs i a,hv,neg_zero]) (ht a) h
    rw [pairing,pairing,he]
  have hb (p q : Form N A) : b (F.chart i p) (F.chart i q) = pairing (F.chart i) Q p q := by
    dsimp only [b]
    rw [hh _ _ _ (hrepr _),pairing_skew _ Q hs,hh _ _ _ (hrepr _),← pairing_skew _ Q hs]
  let B : Biderivation F i :=
    { op := b
      skew := fun x y => pairing_skew _ Q hs _ _
      const := by
        intro a z
        obtain ⟨r,rfl⟩ := F.chart_surjective i z
        rw [hb,pairing,direction_C]
      add := by
        intro x y z
        obtain ⟨p,rfl⟩ := F.chart_surjective i x
        obtain ⟨q,rfl⟩ := F.chart_surjective i y
        obtain ⟨r,rfl⟩ := F.chart_surjective i z
        rw [← map_add,hb,hb,hb,pairing,direction_add]
        rfl
      leibniz := by
        intro x y z
        obtain ⟨p,rfl⟩ := F.chart_surjective i x
        obtain ⟨q,rfl⟩ := F.chart_surjective i y
        obtain ⟨r,rfl⟩ := F.chart_surjective i z
        rw [← map_mul,hb,hb,hb,pairing,direction_mul]
        rfl }
  refine ⟨B,?_⟩
  funext a c
  change b (F.chart i (X a)) (F.chart i (X c)) = _
  rw [hb,pairing,direction_X,direction_X]

end NcCubic.Paper.Family.Biderivation
