/-
# Macroscopic conservative pencil profile contacts

Adapted from: here:o078

Own x0283 code from PencilContactReserve.lean, commit79a62e99,
Submission/Obl/br3_rw_subcritical_step/PencilContactReserve.lean.
A vertical reserve makes both ORIGINAL integer horizons macroscopic.
The weighted-average clipping errors remain explicit, and the fine
pencil dimension may be zero. No point-excess capture or incidence
information gain is asserted.
-/
import Submission.Lib.BR3PencilProfiles

namespace Submission.Lib.BR3PencilReserve

/-- A vertical reserve larger than the endpoint errors keeps any actual
quadratic contact away from BOTH ends of the original finite horizon.
The constants depend only on the genuine upper increment bound. -/
theorem quadratic_contact_interior_bounds (f : ℕ → ℝ)
    {n k : ℕ} {s β R E U M : ℝ}
    (hn : 2 ≤ n) (hk0 : 0 < k) (hkn : k < n)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : 1 ≤ M)
    (hβ : 0 ≤ β) (hR : 0 < R) (hRn : R ≤ n)
    (hE : E ≤ R/4) (hU : U ≤ R/4)
    (hmono : ∀ j ≤ n, f 0 ≤ f j)
    (hupper : ∀ i j : ℕ, i ≤ j → j ≤ n →
      f j-f i ≤ M*((j:ℝ)-i)+U)
    (hend : s*n-E ≤ f n-f 0)
    (hlower : ∀ j ≤ n, s*j+β*j*((n:ℝ)-j)-R ≤ f j-f 0)
    (hcontact : f k-f 0=s*k+β*k*((n:ℝ)-k)-R) :
    β*n ≤ 8*(M+2) ∧
      R/2 ≤ 16*(M+2)*k ∧ R/2 ≤ 16*(M+2)*((n:ℝ)-k) := by
  let m := n/2
  have hm : m ≤ n := by dsimp [m]; omega
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmquarter : (n:ℝ) ≤ 4*m := by
    exact_mod_cast (show n ≤ 4*m by dsimp [m]; omega)
  have hmhalf : 2*(m:ℝ) ≤ n := by
    exact_mod_cast (show 2*m ≤ n by dsimp [m]; omega)
  have hmn : (m:ℝ) ≤ n := Nat.cast_le.mpr hm
  have hden : (n:ℝ)*n ≤ 8*m*((n:ℝ)-m) := by
    have hh := mul_le_mul
      (show (n:ℝ)/4 ≤ m by linarith only [hmquarter])
      (show (n:ℝ)/2 ≤ (n:ℝ)-m by linarith only [hmhalf])
      (show (0:ℝ) ≤ (n:ℝ)/2 by positivity) hm0
    nlinarith only [hh]
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hsm := mul_nonneg hs hm0
  have hMm := mul_le_mul_of_nonneg_left hmn hM0
  have hlowm := hlower m hm
  have hupm := hupper 0 m (Nat.zero_le _) hm
  have hcost : β*m*((n:ℝ)-m) ≤ (M+2)*n := by
    simp only [Nat.cast_zero,sub_zero] at hupm
    nlinarith only [hlowm,hupm,hMm,hRn,hU,hsm,hn0]
  have hβden := mul_le_mul_of_nonneg_left hden hβ
  have hcancel : (β*(n:ℝ))*n ≤ (8*(M+2))*n := by
    nlinarith only [hβden,hcost]
  have hβn : β*n ≤ 8*(M+2) :=
    (mul_le_mul_iff_left₀ hnpos).mp hcancel
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have htail : 0 ≤ (n:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr hkn.le)
  have hleftβ : β*((n:ℝ)-k) ≤ 8*(M+2) := by
    exact (mul_le_mul_of_nonneg_left (by linarith only [hk]) hβ).trans hβn
  have hleftterm := mul_le_mul_of_nonneg_right hleftβ hk
  have hleftprice : s+8*(M+2) ≤ 16*(M+2) := by
    linarith only [hs1,hM]
  have hleftcharge := mul_le_mul_of_nonneg_right hleftprice hk
  have hpoint := hmono k hkn.le
  have hleft : R/2 ≤ 16*(M+2)*k := by
    nlinarith only [hpoint,hcontact,hleftterm,hleftcharge,hR.le]
  have hrightβ : β*k ≤ 8*(M+2) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkn.le) hβ).trans hβn
  have hrightterm := mul_le_mul_of_nonneg_right hrightβ htail
  have hrightprice : M-s+8*(M+2) ≤ 16*(M+2) := by
    linarith only [hs,hM]
  have hrightcharge := mul_le_mul_of_nonneg_right hrightprice htail
  have hpointtail := hupper k n hkn.le le_rfl
  have hright : R/2 ≤ 16*(M+2)*((n:ℝ)-k) := by
    nlinarith only [hpointtail,hend,hcontact,hrightterm,hrightcharge,hU,hE]
  exact ⟨hβn,hleft,hright⟩

/-- The accepted finite-profile contact selector with an explicit
reserve supplies uniformly interior ORIGINAL integer levels. This is
compatible with arbitrary nonconcave pencil profiles. -/
theorem exists_interior_quadratic_contact (f : ℕ → ℝ)
    {n : ℕ} {s R E U M : ℝ}
    (hn : 2 ≤ n) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : 1 ≤ M)
    (hR : 0 < R) (hRn : R ≤ n) (hE : E ≤ R/4) (hU : U ≤ R/4)
    (hmono : ∀ j ≤ n, f 0 ≤ f j)
    (hupper : ∀ i j : ℕ, i ≤ j → j ≤ n →
      f j-f i ≤ M*((j:ℝ)-i)+U)
    (hbase : ∀ j ≤ n, s*j-E ≤ f j-f 0) :
    ∃ (k : ℕ) (β : ℝ), 0 < k ∧ k < n ∧ 0 ≤ β ∧
      (∀ j ≤ n, s*j+β*j*((n:ℝ)-j)-R ≤ f j-f 0) ∧
      f k-f 0=s*k+β*k*((n:ℝ)-k)-R ∧
      β*n ≤ 8*(M+2) ∧ R/2 ≤ 16*(M+2)*k ∧
        R/2 ≤ 16*(M+2)*((n:ℝ)-k) := by
  have hER : E ≤ R := by linarith only [hE,hR]
  obtain ⟨k,hk,hkn,β,hβ,hlower,hcontact⟩ :=
    Submission.Lib.BR3PencilProfiles.exists_quadratic_contact (n:=n) (s:=s) (E:=R)
      f hn hR.le (by
      intro j hj
      have hh := hbase j hj
      linarith only [hh,hER])
  have hb := quadratic_contact_interior_bounds f hn hk hkn hs hs1 hM hβ hR hRn
    hE hU hmono hupper (hbase n le_rfl) hlower hcontact
  exact ⟨k,β,hk,hkn,hβ,hlower,hcontact,hb⟩

/-- A conserved scalar budget changes by only the two displayed
one-sided clipping errors. -/
theorem conservative_minmax_budget {A B C K L V : ℝ}
    (hconserve : A+B=C) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hA : A ≤ K+L) (hB : -V ≤ B) :
    C-L ≤ min A K+max B 0 ∧ min A K+max B 0 ≤ C+V := by
  have hmin : A-L ≤ min A K := le_min (by linarith only [hL])
    (by linarith only [hA])
  have hmax : max B 0 ≤ B+V := max_le (by linarith only [hV])
    (by linarith only [hB])
  constructor
  · have hb := le_max_left B 0
    linarith only [hmin,hb,hconserve]
  · have ha := min_le_left A K
    linarith only [ha,hmax,hconserve]

/-- The conservative two-chord selector can be made uniformly interior
while keeping its coarse and fine dimensions in their genuine ranges.
The reserve is charged explicitly in both weighted-average errors. -/
theorem exists_macroscopic_conservative_chords (f : ℕ → ℝ)
    {n : ℕ} {s R E U V M : ℝ}
    (hn : 2 ≤ n) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : 1 ≤ M)
    (hR : 0 < R) (hRn : R ≤ n) (hE : E ≤ R/4)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ n → f i ≤ f j)
    (hstep : ∀ i j : ℕ, i ≤ j → j ≤ n → f j-f i ≤ M*((j:ℝ)-i))
    (hbase : ∀ j ≤ n, s*j-E ≤ f j-f 0)
    (hupper : ∀ j ≤ n, f j-f 0 ≤ j+U)
    (hend : f n-f 0 ≤ s*n+V) :
    ∃ (k : ℕ) (p σ : ℝ), 0 < k ∧ k < n ∧
      R/2 ≤ 16*(M+2)*k ∧ R/2 ≤ 16*(M+2)*((n:ℝ)-k) ∧
      s ≤ p ∧ p ≤ 1 ∧ 0 ≤ σ ∧ σ ≤ s ∧
      s*n-(R+U) ≤ p*k+σ*((n:ℝ)-k) ∧
      p*k+σ*((n:ℝ)-k) ≤ s*n+(R+V) ∧
      (∀ j ≤ k, p*j-R ≤ f j-f 0) ∧
      (∀ j : ℕ, k ≤ j → j ≤ n → σ*((j:ℝ)-k) ≤ f j-f k) := by
  obtain ⟨k,β,hk,hkn,hβ,hlower,hcontact,_hβn,hleft,hright⟩ :=
    exists_interior_quadratic_contact (U:=0) f hn hs hs1 hM hR hRn hE
      (by linarith only [hR])
      (fun j hj => hmono 0 j (Nat.zero_le _) hj)
      (by simpa only [add_zero] using hstep) hbase
  obtain ⟨hcoarse,hfine,hbudget⟩ :=
    Submission.Lib.BR3PencilProfiles.chords_of_quadratic_contact
      f hβ hkn.le hlower hcontact
  let p₀ := s+β*((n:ℝ)-k)
  let σ₀ := s-β*k
  let p := min p₀ 1
  let σ := max σ₀ 0
  have hkR : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have htail : 0 ≤ (n:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr hkn.le)
  have hps : s ≤ p₀ := by
    dsimp [p₀]
    exact le_add_of_nonneg_right (mul_nonneg hβ htail)
  have hσs : σ₀ ≤ s := by
    dsimp [σ₀]
    exact sub_le_self _ (mul_nonneg hβ hkR)
  have hvalue : p₀*k=f k-f 0+R := by dsimp [p₀]; nlinarith only [hcontact]
  have hA : p₀*k ≤ (k:ℝ)+(R+U) := by
    have hh := hupper k hkn.le
    linarith only [hvalue,hh]
  have hB : -(R+V) ≤ σ₀*((n:ℝ)-k) := by
    have hm := hmono k n hkn.le le_rfl
    change p₀*k+σ₀*((n:ℝ)-k)=s*n at hbudget
    linarith only [hm,hvalue,hbudget,hend]
  have hclamp := conservative_minmax_budget hbudget (add_nonneg hR.le hU)
    (add_nonneg hR.le hV) hA hB
  have hclamp' :
      s*n-(R+U) ≤ p*k+σ*((n:ℝ)-k) ∧
      p*k+σ*((n:ℝ)-k) ≤ s*n+(R+V) := by
    simpa only [p,σ,min_mul_of_nonneg p₀ 1 hkR,one_mul,
      max_mul_of_nonneg σ₀ 0 htail,zero_mul] using hclamp
  refine ⟨k,p,σ,hk,hkn,hleft,hright,le_min hps hs1,min_le_right _ _,
    le_max_right _ _,max_le hσs hs,hclamp'.1,hclamp'.2,?_,?_⟩
  · intro j hjk
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right
      (min_le_left p₀ 1) (Nat.cast_nonneg j)) R).trans (hcoarse j hjk)
  · intro j hkj hjn
    have hlen : 0 ≤ (j:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr hkj)
    dsimp [σ]
    rw [max_mul_of_nonneg σ₀ 0 hlen,zero_mul]
    exact max_le (hfine j hkj hjn) (sub_nonneg.mpr (hmono k j hkj hjn))

end Submission.Lib.BR3PencilReserve
