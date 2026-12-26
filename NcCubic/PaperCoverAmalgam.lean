/- Universal property of independent blocks with shared central variables. -/
module

public import NcCubic.PaperCoverProduct

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial BlockRank

variable {k m : ℕ}

abbrev centerInBlock (m : ℕ) :=
  (rename (Sum.inr : Fin m → Fin 3 ⊕ Fin m) (R := ℂ)).toRingHom

abbrev centerInTotal (k m : ℕ) :=
  (rename (Sum.inr : Fin m → BlockIndex k m) (R := ℂ)).toRingHom

abbrev blockInTotal (s : Fin k) (m : ℕ) :=
  (rename (blockVariable s (m := m)) (R := ℂ)).toRingHom

theorem polynomial_amalgam (k m : ℕ) :
    RingAmalgam (fun _ : Fin k => centerInBlock m) (centerInTotal k m)
      (fun s => blockInTotal s m) := by
  intro A _ a b hb
  let x : BlockIndex k m → A :=
    Sum.elim (fun p => b p.1 (X (.inl p.2))) (fun j => a (X j))
  let c := eval₂Hom (a.comp C) x
  have hu : c.comp (centerInTotal k m) = a := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change c (rename Sum.inr (C z)) = _
      rw [rename_C, eval₂Hom_C]
      rfl
    · intro j
      change c (rename Sum.inr (X j)) = _
      rw [rename_X, eval₂Hom_X']
      rfl
  have hs (s : Fin k) : c.comp (blockInTotal s m) = b s := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change c (rename (blockVariable s) (C z)) = _
      rw [rename_C, eval₂Hom_C]
      have he := DFunLike.congr_fun (hb s) (C z)
      change b s (rename Sum.inr (C z)) = a (C z) at he
      rw [rename_C] at he
      exact he.symm
    · rintro (i | j)
      · change c (rename (blockVariable s) (X (.inl i))) = _
        rw [rename_X, eval₂Hom_X']
        rfl
      · change c (rename (blockVariable s) (X (.inr j))) = _
        rw [rename_X, eval₂Hom_X']
        have he := DFunLike.congr_fun (hb s) (X j)
        change b s (rename Sum.inr (X j)) = a (X j) at he
        rw [rename_X] at he
        exact he.symm
  refine ⟨c,⟨hu,hs⟩,?_⟩
  rintro d ⟨hdu,hds⟩
  apply MvPolynomial.ringHom_ext
  · intro z
    have he := DFunLike.congr_fun (hdu.trans hu.symm) (C z)
    change d (rename Sum.inr (C z)) = c (rename Sum.inr (C z)) at he
    rwa [rename_C] at he
  · rintro (⟨s,i⟩ | j)
    · have he := DFunLike.congr_fun ((hds s).trans (hs s).symm) (X (.inl i))
      change d (rename (blockVariable s) (X (.inl i))) =
        c (rename (blockVariable s) (X (.inl i))) at he
      rw [rename_X] at he
      exact he
    · have he := DFunLike.congr_fun (hdu.trans hu.symm) (X j)
      change d (rename Sum.inr (X j)) = c (rename Sum.inr (X j)) at he
      rwa [rename_X] at he

end NcCubic.Paper.CriticalCover
