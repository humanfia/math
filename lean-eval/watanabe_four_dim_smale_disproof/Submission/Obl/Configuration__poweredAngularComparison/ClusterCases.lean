import Submission.Obl.Configuration__poweredAngularComparison.CutScales
import Submission.Obl.Configuration__poweredAngularComparison.SectorExterior

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Submission.Lib TetrahedronIntegral

noncomputable section

theorem small_refl (O : Order) (k : Fin 16) (v : Fin 5) : small O k v v := by
  have h : crossed O v v = ∅ := by
    ext g
    simp [crossed,crosses]
  simp only [small,peak,h,Finset.sup_empty]
  exact Nat.zero_le _

theorem small_comm (O : Order) (k : Fin 16) (v w : Fin 5) : small O k v w ↔ small O k w v := by
  simp only [small,peak_comm O v w]

theorem small_trans (O : Order) {k : Fin 16} {v w y : Fin 5} (h : small O k v w) (h' : small O k w y) :
    small O k v y := by
  have H : (peak O v y).val ≤ (max (peak O v w) (peak O w y)).val := peak_triangle O v y w
  change (peak O v y).val ≤ k.val
  exact H.trans (max_le h h')

theorem cluster_cases (O : Order) (k : Fin 16) :
    (∀ i j : Fin 4, small O k i.succ j.succ) ∨
    (∀ i j : Fin 4, i ≠ j → ¬small O k i.succ j.succ) ∨
    ∃ i j l : Fin 4, i ≠ j ∧ small O k i.succ j.succ ∧ ¬small O k i.succ l.succ := by
  by_cases hall : ∀ i j : Fin 4, small O k i.succ j.succ
  · exact Or.inl hall
  by_cases hsep : ∀ i j : Fin 4, i ≠ j → ¬small O k i.succ j.succ
  · exact Or.inr (Or.inl hsep)
  push Not at hsep
  obtain ⟨i,j,hij,h⟩ := hsep
  right; right
  have h' : ¬∀ l : Fin 4, small O k i.succ l.succ :=
    fun hc ↦ hall fun a b ↦ small_trans O ((small_comm O k _ _).mp (hc a)) (hc b)
  push Not at h'
  obtain ⟨l,hl⟩ := h'
  exact ⟨i,j,l,hij,h,hl⟩

theorem small_of_crosses (O : Order) {k : Fin 16} {i j : Fin 5}
    (h : ∀ g : Gap, crosses O i j g → (O.rank (some g)).val ≤ k.val) : small O k i j := by
  change peak O i j ≤ (⟨k.val,by omega⟩ : Fin 17)
  exact Finset.sup_le fun g hg ↦ h g (Finset.mem_filter.mp hg).2

private theorem anchor_crosses (O : Order) (g : Gap) : ∃ v : Fin 4, crosses O 0 v.succ g := by
  have hn {v : Fin 5} (h : crosses O 0 v g) : v ≠ 0 := by
    rintro rfl
    obtain ⟨h₁,h₂⟩ := h
    simp only [min_self,max_self] at h₁ h₂
    omega
  suffices H : ∃ v : Fin 5, crosses O 0 v g by
    obtain ⟨v,h⟩ := H
    obtain ⟨w,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (hn h)
    exact ⟨w,h⟩
  by_cases h : (O.place g.1 0).val ≤ g.2.val
  · refine ⟨(O.place g.1).symm 4,?_⟩
    unfold crosses
    rw [Equiv.apply_symm_apply]
    change min _ 4 ≤ _ ∧ _ < max _ 4
    omega
  · refine ⟨(O.place g.1).symm 0,?_⟩
    unfold crosses
    rw [Equiv.apply_symm_apply]
    change min _ 0 ≤ _ ∧ _ < max _ 0
    omega

theorem exists_pole (O : Order) {k : Fin 16} {z : Z} (hs : Simple k (scales z))
    (hk : (O.rank none).val ≤ k.val) : ∃ i : Fin 4, pole O i.succ z := by
  obtain ⟨q,hq⟩ := O.rank.surjective (16 : Fin 17)
  cases q with
  | none =>
    change _ = (16 : Fin 17) at hq
    rw [hq] at hk
    change 16 ≤ k.val at hk
    omega
  | some g =>
    obtain ⟨v,hv⟩ := anchor_crosses O g
    refine ⟨v,(denominator_face O hs _ _).mpr ⟨hk,?_⟩⟩
    intro h
    have H : (O.rank (some g)).val ≤ (peak O 0 v.succ).val := rank_le_peak O hv
    rw [hq] at H
    change 16 ≤ _ at H
    change _ ≤ k.val at h
    omega

theorem all_poles_of_cluster (O : Order) {k : Fin 16} {z : Z} (hs : Simple k (scales z))
    (hk : (O.rank none).val ≤ k.val) (hall : ∀ i j : Fin 4, small O k i.succ j.succ) (j : Fin 4) :
    pole O j.succ z := by
  obtain ⟨i,hi⟩ := exists_pole O hs hk
  by_contra h
  exact den_finite O h (fun hd ↦ ((denominator_face O hs _ _).mp hd).2 (hall j i)) hi

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
