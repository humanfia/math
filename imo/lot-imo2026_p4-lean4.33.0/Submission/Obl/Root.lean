import ChallengeDeps
import Submission.Helpers
namespace Submission.IMO2026P4

open _root_.IMO2026P4

/-- The answer: exactly the θ for which 180 is a positive integer multiple of θ
    (equivalently, θ = 180 / m for some integer m ≥ 2). -/
def answer : Set ℝ := {θ | ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) * θ = 180}

-- ======================= helpers (private) =======================

/-- Triangles all of whose angles are ≤ 90 (the "acute-or-right" region; a barrier for θ > 90). -/
private def B (s : Multiset ℝ) : Prop := ∀ a ∈ s, a ≤ 90

/-- A decomposition of membership in a 3-element multiset. -/
private theorem mem3 (x a b c : ℝ) : x ∈ ({a, b, c} : Multiset ℝ) → x = a ∨ x = b ∨ x = c := by
  intro hx
  rcases Multiset.mem_cons.mp hx with (rfl | hx')
  · left; rfl
  · rcases Multiset.mem_cons.mp hx' with (rfl | hx'')
    · right; left; rfl
    · rcases Multiset.mem_cons.mp hx'' with (rfl | h)
      · right; right; rfl
      · cases h

/-- The 2nd / 3rd entries of a 3-multiset are members. -/
private theorem mem23 (a b c : ℝ) :
    b ∈ ({a, b, c} : Multiset ℝ) ∧ c ∈ ({a, b, c} : Multiset ℝ) :=
  ⟨Multiset.mem_cons.2 (Or.inr (Multiset.mem_cons.2 (Or.inl rfl))),
   Multiset.mem_cons.2 (Or.inr (Multiset.mem_cons.2 (Or.inr (Multiset.mem_cons.2 (Or.inl rfl)))))⟩

/-- A cut of a triangle has both children as triangles. -/
private theorem cut_child_tri (s L R : Multiset ℝ) (hT : IsTriangle s) (hcut : IsCut s L R) :
    IsTriangle L ∧ IsTriangle R := by
  obtain ⟨α, β, γ, x, hsum, hx1, hx2, hL, hR⟩ := hcut
  -- β, γ are angles of the triangle s, hence positive.
  have hb : 0 < β := by
    have : β ∈ s := by rw [hsum]; exact (mem23 _ _ _).1
    exact hT.2.1 β this
  have hc : 0 < γ := by
    have : γ ∈ s := by rw [hsum]; exact (mem23 _ _ _).2
    exact hT.2.1 γ this
  have hLtri : IsTriangle L := by
    rw [hL]
    refine ⟨?_, ?_, ?_⟩
    · simp
    · intro a ha
      rcases mem3 _ _ _ _ ha with (rfl | ha)
      · exact hb
      · rcases ha with (rfl | rfl)
        · exact lt_trans hc hx1
        · exact sub_pos.mpr hx2
    · simp
  have hRtri : IsTriangle R := by
    rw [hR]
    refine ⟨?_, ?_, ?_⟩
    · simp
    · intro a ha
      rcases mem3 _ _ _ _ ha with (rfl | ha)
      · exact hc
      · rcases ha with (rfl | rfl)
        · have : x < 180 := by linarith [hx2, hb]
          exact sub_pos.mpr this
        · exact sub_pos.mpr hx1
    · simp
  exact ⟨hLtri, hRtri⟩

/-- General barrier: if `S` contains no θ-triangle and every cut of an S-triangle has an
  S-child, then no S-triangle is a Mulan win for θ. -/
private theorem barrier_not_wins {θ : ℝ} (S : Multiset ℝ → Prop)
    (h_no_theta : ∀ s, S s → IsTriangle s → ¬ HasAngle θ s)
    (h_closed : ∀ s L R, S s → IsTriangle s → IsCut s L R → S L ∨ S R)
    (h_child : ∀ s L R, IsTriangle s → IsCut s L R → IsTriangle L ∧ IsTriangle R) :
    ∀ s, S s → IsTriangle s → ¬ MulanWins θ s := by
  intro s hS hT hMW
  -- Prove by the recursor. The motive is `motive t h := S t → IsTriangle t → False`
  -- (independent of the derivation `h`).
  let C : (t : Multiset ℝ) → MulanWins θ t → Prop := fun t _h => S t → IsTriangle t → False
  have H : C s hMW := MulanWins.rec (motive := C)
    (fun {t} h ht hs => (h_no_theta t ht hs) h)
    (fun {t L R} hcut hL hR ihL ihR ht hs =>
      let hc := h_child t L R hs hcut
      (h_closed t L R ht hs hcut).elim (fun hSL => ihL hSL hc.1) (fun hSR => ihR hSR hc.2))
    hMW
  exact H hS hT

/-- No B-triangle contains θ > 90. -/
private theorem B_no_theta (θ : ℝ) (hθ : θ > 90) (s : Multiset ℝ) (hS : B s) (_hT : IsTriangle s) :
    ¬ HasAngle θ s := by
  intro h
  have hθ90 : θ ≤ 90 := hS θ h
  exact (lt_irrefl 90) (lt_of_lt_of_le hθ hθ90)

/-- Every cut of a B-triangle has a child in B. -/
private theorem B_closed (s L R : Multiset ℝ) (hS : B s) (hT : IsTriangle s) (hcut : IsCut s L R) :
    B L ∨ B R := by
  obtain ⟨α, β, γ, x, hsum, hx1, hx2, hL, hR⟩ := hcut
  have hα : α ≤ 90 := hS α (by rw [hsum]; exact Multiset.mem_cons.2 (Or.inl rfl))
  have hβ : β ≤ 90 := hS β (by rw [hsum]; exact (mem23 _ _ _).1)
  have hγ : γ ≤ 90 := hS γ (by rw [hsum]; exact (mem23 _ _ _).2)
  have hsum180 : α + β + γ = 180 := by
    have h1 : s.sum = 180 := hT.2.2
    rw [hsum] at h1
    simp at h1
    linarith
  by_cases hx : x ≤ 90
  · -- x ≤ 90: the left child L = {β, x, 180-β-x} is in B.
    left
    rw [hL]
    intro a ha
    rcases mem3 _ _ _ _ ha with (rfl | ha)
    · exact hβ
    · rcases ha with (rfl | rfl)
      · exact hx
      · -- 180 - β - x ≤ 90, from β + x ≥ 90 (since x > γ and β + γ = 180 - α ≥ 90).
        have h90 : 90 ≤ β + γ := by linarith [hsum180, hα]
        have hbx : 90 < β + x := by linarith [hx1, h90]
        linarith
  · -- x > 90: the right child R = {γ, 180-x, x-γ} is in B.
    right
    rw [hR]
    intro a ha
    rcases mem3 _ _ _ _ ha with (rfl | ha)
    · exact hγ
    · rcases ha with (rfl | rfl)
      · -- 180 - x ≤ 90, from x > 90 (i.e. ¬ x ≤ 90).
        linarith [hx]
      · -- x - γ ≤ 90, from x < 180 - β ≤ 90 + γ (since α ≤ 90).
        have h180b : 180 - β ≤ 90 + γ := by linarith [hsum180, hα]
        linarith [hx2, h180b]

/-- `s` has an angle that is a positive integer multiple of θ. -/
private def HasKTheta (θ : ℝ) (s : Multiset ℝ) : Prop :=
  ∃ a ∈ s, ∃ k : ℕ, 0 < k ∧ a = (k : ℝ) * θ

/-- A triangle with no k·θ-angle has no θ-angle. -/
private theorem no_ktheta_no_theta {θ : ℝ} (s : Multiset ℝ) :
    ¬ HasKTheta θ s → ¬ HasAngle θ s := fun h hth =>
  h ⟨θ, hth, 1, by norm_num, by ring⟩

/-- If 180 is not a positive integer multiple of θ, then every cut of a triangle with no
    k·θ-angle has a child with no k·θ-angle (the no-k·θ-angle set is cut-closed). -/
private theorem ktheta_cut_closed {θ : ℝ} (hθ0 : 0 < θ)
    (hnot180 : ∀ n : ℕ, 0 < n → (180 : ℝ) ≠ (n : ℝ) * θ)
    (s L R : Multiset ℝ) (hs : ¬ HasKTheta θ s) (hT : IsTriangle s) (hcut : IsCut s L R) :
    ¬ HasKTheta θ L ∨ ¬ HasKTheta θ R := by
  obtain ⟨α, β, γ, x, hsum, hx1, hx2, hL, hR⟩ := hcut
  have hα : ¬ ∃ k : ℕ, 0 < k ∧ α = (k : ℝ) * θ := by
    intro h
    obtain ⟨k, hk, hkeq⟩ := h
    exact hs ⟨α, by rw [hsum]; exact Multiset.mem_cons.2 (Or.inl rfl), k, hk, hkeq⟩
  have hβ : ¬ ∃ k : ℕ, 0 < k ∧ β = (k : ℝ) * θ := by
    intro h
    obtain ⟨k, hk, hkeq⟩ := h
    exact hs ⟨β, by rw [hsum]; exact (mem23 _ _ _).1, k, hk, hkeq⟩
  have hγ : ¬ ∃ k : ℕ, 0 < k ∧ γ = (k : ℝ) * θ := by
    intro h
    obtain ⟨k, hk, hkeq⟩ := h
    exact hs ⟨γ, by rw [hsum]; exact (mem23 _ _ _).2, k, hk, hkeq⟩
  have hb : 0 < β := by
    have : β ∈ s := by rw [hsum]; exact (mem23 _ _ _).1
    exact hT.2.1 β this
  have hc : 0 < γ := by
    have : γ ∈ s := by rw [hsum]; exact (mem23 _ _ _).2
    exact hT.2.1 γ this
  -- Suppose, for contradiction, that both L and R have a k·θ-angle.
  by_contra h
  push Not at h
  obtain ⟨hLk, hRk⟩ := h
  -- L = {β, x, 180-β-x} has a k·θ-angle; β is not one, so x = k·θ or 180-β-x = k·θ.
  have hLopt : (∃ k : ℕ, 0 < k ∧ x = (k : ℝ) * θ) ∨ (∃ k : ℕ, 0 < k ∧ 180 - β - x = (k : ℝ) * θ) := by
    obtain ⟨a, ha, k, hk, hkeq⟩ := hLk
    rw [hL] at ha
    rcases mem3 _ _ _ _ ha with (rfl | ha)
    · -- a = β, but β is not a k·θ-angle.
      exfalso
      exact hβ ⟨k, hk, hkeq⟩
    · rcases ha with (rfl | rfl)
      · -- a = x.
        left
        exact ⟨k, hk, hkeq⟩
      · -- a = 180 - β - x.
        right
        exact ⟨k, hk, hkeq⟩
  -- R = {γ, 180-x, x-γ} has a k·θ-angle; γ is not one, so 180-x = k·θ or x-γ = k·θ.
  have hRopt : (∃ k : ℕ, 0 < k ∧ 180 - x = (k : ℝ) * θ) ∨ (∃ k : ℕ, 0 < k ∧ x - γ = (k : ℝ) * θ) := by
    obtain ⟨a, ha, k, hk, hkeq⟩ := hRk
    rw [hR] at ha
    rcases mem3 _ _ _ _ ha with (rfl | ha)
    · -- a = γ, but γ is not a k·θ-angle.
      exfalso
      exact hγ ⟨k, hk, hkeq⟩
    · rcases ha with (rfl | rfl)
      · -- a = 180 - x.
        left
        exact ⟨k, hk, hkeq⟩
      · -- a = x - γ.
        right
        exact ⟨k, hk, hkeq⟩
  rcases hLopt with (hLx | hLr)
  · -- x = k·θ.
    rcases hRopt with (hR180x | hRxg)
    · -- 180-x = k'·θ, so 180 = (k+k')·θ, contradicting hnot180.
      obtain ⟨k, hk, hkeq⟩ := hLx
      obtain ⟨k', hk', hkeq'⟩ := hR180x
      have h180 : (180 : ℝ) = (k + k' : ℝ) * θ := by
        calc _ = x + (180 - x) := by ring
          _ = (k : ℝ) * θ + (k' : ℝ) * θ := by rw [hkeq', hkeq]
          _ = (k + k' : ℝ) * θ := by ring
      exfalso
      exact hnot180 (k + k') (add_pos hk hk') (by simpa using h180)
    · -- x-γ = k'·θ, so γ = (k-k')·θ is a k·θ-angle, contradicting hγ.
      obtain ⟨k, hk, hkeq⟩ := hLx
      obtain ⟨k', hk', hkeq'⟩ := hRxg
      have hg : γ = ((k : ℝ) - (k' : ℝ)) * θ := by
        calc _ = x - (x - γ) := by ring
          _ = (k : ℝ) * θ - (k' : ℝ) * θ := by rw [hkeq', hkeq]
          _ = ((k : ℝ) - (k' : ℝ)) * θ := by ring
      have hkge : k' < k := by
        by_contra hnn
        have : (k : ℝ) - (k' : ℝ) ≤ 0 := by
          have : (k' : ℝ) ≥ (k : ℝ) := by exact_mod_cast (by omega)
          linarith
        have hγnn : γ ≤ 0 := by nlinarith [hθ0, this]
        linarith [hc, hγnn]
      have hkgamma : γ = (Nat.cast (k - k') : ℝ) * θ := by
        rw [Nat.cast_sub (le_of_lt hkge)]
        exact hg
      exfalso
      exact hγ ⟨k - k', Nat.sub_pos_of_lt hkge, hkgamma⟩
  · -- 180-β-x = k·θ.
    rcases hRopt with (hR180x | hRxg)
    · -- 180-x = k'·θ, so β = (k'-k)·θ is a k·θ-angle, contradicting hβ.
      obtain ⟨k, hk, hkeq⟩ := hLr
      obtain ⟨k', hk', hkeq'⟩ := hR180x
      have hb' : β = ((k' : ℝ) - (k : ℝ)) * θ := by
        calc _ = (180 - x) - (180 - β - x) := by ring
          _ = (k' : ℝ) * θ - (k : ℝ) * θ := by rw [hkeq', hkeq]
          _ = ((k' : ℝ) - (k : ℝ)) * θ := by ring
      have hkge : k < k' := by
        by_contra hnn
        have : (k' : ℝ) - (k : ℝ) ≤ 0 := by
          have : (k : ℝ) ≥ (k' : ℝ) := by exact_mod_cast (by omega)
          linarith
        have hbnn : β ≤ 0 := by nlinarith [hθ0, this]
        linarith [hb, hbnn]
      have hkbeta : β = (Nat.cast (k' - k) : ℝ) * θ := by
        rw [Nat.cast_sub (le_of_lt hkge)]
        exact hb'
      exfalso
      exact hβ ⟨k' - k, Nat.sub_pos_of_lt hkge, hkbeta⟩
    · -- x-γ = k'·θ, so α = (k+k')·θ is a k·θ-angle, contradicting hα.
      obtain ⟨k, hk, hkeq⟩ := hLr
      obtain ⟨k', hk', hkeq'⟩ := hRxg
      have hα' : α = ((k : ℝ) + (k' : ℝ)) * θ := by
        have hβx : β = 180 - x - (k : ℝ) * θ := by
          calc _ = (180 - x) - (180 - β - x) := by ring
            _ = (180 - x) - (k : ℝ) * θ := by rw [hkeq]
            _ = 180 - x - (k : ℝ) * θ := by ring
        have hγx : γ = x - (k' : ℝ) * θ := by
          calc _ = x - (x - γ) := by ring
            _ = x - (k' : ℝ) * θ := by rw [hkeq']
        have hsum180 : α + β + γ = 180 := by
          have h1 : s.sum = 180 := hT.2.2
          rw [hsum] at h1
          simp at h1
          linarith
        calc α = 180 - β - γ := by linarith [hsum180]
          _ = 180 - (180 - x - (k : ℝ) * θ) - (x - (k' : ℝ) * θ) := by rw [hβx, hγx]
          _ = (k : ℝ) * θ + (k' : ℝ) * θ := by ring
          _ = ((k : ℝ) + (k' : ℝ)) * θ := by ring
      exfalso
      exact hα ⟨k + k', add_pos hk hk', by simpa using hα'⟩

-- =============== helpers for the (←) direction (θ = 180 / m) ===============

/-- The open interval `(r, r + p)` of length `p > θ` contains a positive integer
    multiple of `θ`. (Take the least `n` with `n·θ > r`; then `(n-1)·θ ≤ r < n·θ ≤ r+θ < r+p`.) -/
private theorem exists_mult_in_interval (r θ p : ℝ) (hr : 0 < r) (hθ : 0 < θ) (hp : θ < p) :
    ∃ n : ℕ, 1 ≤ n ∧ r < (n : ℝ) * θ ∧ (n : ℝ) * θ < r + p := by
  -- Some multiple of θ exceeds r (Archimedean).
  have harch : ∃ N : ℕ, r < (N : ℝ) * θ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (r / θ)   -- hN : r / θ < (N : ℝ)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hθ] at hN   -- hN : r < (N : ℝ) * θ
    exact hN
  let S := {n : ℕ | r < (n : ℝ) * θ}
  have hnon : S.Nonempty := by
    obtain ⟨N, hN⟩ := harch
    exact ⟨N, hN⟩
  let n := Nat.find hnon
  have hnpos : r < (n : ℝ) * θ := Nat.find_spec hnon
  -- n ≥ 1 (0 ∉ S, since 0·θ = 0 < r is false as r > 0).
  have hnge1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    rw [h0] at hnpos
    simp at hnpos
    linarith [hr]
  -- (n - 1)·θ ≤ r (otherwise n-1 would be a smaller witness).
  have hnm1 : ((n - 1 : ℕ) : ℝ) * θ ≤ r := by
    by_contra h
    have hnm1S : n - 1 ∈ S := by
      rw [Set.mem_ofPred_eq]
      exact not_le.mp h
    have hlt : n - 1 < n := by omega
    exact (lt_irrefl n) (lt_of_le_of_lt (Nat.find_min' hnon hnm1S) hlt)
  -- n·θ = (n-1)·θ + θ ≤ r + θ < r + p.
  have hntop : (n : ℝ) * θ < r + p := by
    have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n))
    rw [← hsub, add_mul, one_mul]
    have hle : ((n - 1 : ℕ) : ℝ) * θ + θ ≤ r + θ := by nlinarith [hnm1]
    have hlt : r + θ < r + p := by linarith [hp]
    linarith
  exact ⟨n, hnge1, hnpos, hntop⟩

/-- `s = {Ap, B, C}` is a triangle with `Ap = (k : ℝ) * θ` (`k ≥ 2`). Cutting at the apex
    `Ap` with parameter `x = C + θ` leaves the left child with a `((k-1)·θ)`-angle (a win by
    the induction hypothesis) and the right child with the `θ`-angle (an immediate win). -/
private theorem win_apex (θ : ℝ) (hθ0 : 0 < θ) (k : ℕ) (hk2 : 2 ≤ k)
    (hIH : ∀ t : Multiset ℝ, IsTriangle t → HasAngle (((k - 1 : ℕ) : ℝ) * θ) t → MulanWins θ t)
    (s : Multiset ℝ) (hT : IsTriangle s)
    (Ap B C : ℝ) (hs : s = {Ap, B, C}) (hAp : Ap = (k : ℝ) * θ) :
    MulanWins θ s := by
  have hsum : Ap + B + C = 180 := by
    have : s.sum = 180 := hT.2.2
    rw [hs] at this
    simp at this
    linarith [this]
  let x : ℝ := C + θ
  have hx1 : C < x := by linarith [hθ0]
  have hx2 : x < 180 - B := by
    have h180B : 180 - B = Ap + C := by linarith [hsum]
    rw [h180B, hAp]
    have h1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega)
    nlinarith [hθ0]
  let L : Multiset ℝ := ({B, x, 180 - B - x} : Multiset ℝ)
  let R : Multiset ℝ := ({C, 180 - x, x - C} : Multiset ℝ)
  have hcut : IsCut s L R := ⟨Ap, B, C, x, hs, hx1, hx2, rfl, rfl⟩
  have hc := cut_child_tri s L R hT hcut
  -- The third angle of L is 180 - B - x = Ap - θ = (k-1)·θ.
  have hL3 : (((k - 1 : ℕ) : ℝ) * θ) = 180 - B - x := by
    have h180BC : 180 - B - C = Ap := by linarith [hsum]
    have : 180 - B - x = Ap - θ := by
      rw [show x = C + θ by rfl]
      linarith [h180BC]
    rw [this, hAp]
    have hsub : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
    rw [hsub, add_mul, one_mul]
    linarith
  have hLmem : (((k - 1 : ℕ) : ℝ) * θ) ∈ L := by
    rw [show L = {B, x, 180 - B - x} by rfl, hL3]
    simp
  have hLwin : MulanWins θ L := hIH L hc.1 hLmem
  -- The third angle of R is x - C = θ.
  have hRtheta : θ ∈ R := by
    rw [show R = {C, 180 - x, x - C} by rfl]
    have hxC : x - C = θ := by rw [show x = C + θ by rfl]; ring
    rw [hxC]
    simp
  exact MulanWins.move hcut hLwin (MulanWins.win hRtheta)

-- ======================= the theorem =======================

theorem result (θ : ℝ) (hθ0 : 0 < θ) (hθ180 : θ < 180) :
    MulanCanGuarantee θ ↔ θ ∈ answer := by
  constructor
  · -- (→) MulanCanGuarantee θ  ⇒  θ ∈ answer (180 is a positive integer multiple of θ).
    intro hMC
    by_contra h
    -- h : ¬ θ ∈ answer. Hence 180 is not a positive integer multiple of θ.
    have hnot180 : ∀ n : ℕ, 0 < n → (180 : ℝ) ≠ (n : ℝ) * θ := by
      intro n hn
      by_contra heq
      by_cases hn1 : n = 1
      · subst hn1
        have hθeq : θ = 180 := by
          ring_nf at heq
          exact heq.symm
        linarith [hθeq, hθ180]
      · have hn2 : 2 ≤ n := by omega
        exact h ⟨n, hn2, heq.symm⟩
    by_cases h90 : 90 < θ
    · -- θ > 90: the barrier B at {90,45,45}.
      have htri : IsTriangle {90, 45, 45} := by
        refine ⟨?_, ?_, ?_⟩
        · simp
        · intro a ha
          rcases mem3 _ _ _ _ ha with (h1 | h2)
          · rw [h1]; norm_num
          · rcases h2 with (h2a | h2b)
            · rw [h2a]; norm_num
            · rw [h2b]; norm_num
        · norm_num
      have hB : B {90, 45, 45} := by
        intro a ha
        rcases mem3 _ _ _ _ ha with (h1 | h2)
        · linarith [h1]
        · rcases h2 with (h2a | h2b)
          · linarith [h2a]
          · linarith [h2b]
      have hnot : ¬ MulanWins θ {90, 45, 45} :=
        barrier_not_wins B (B_no_theta θ h90) B_closed cut_child_tri {90, 45, 45} hB htri
      exact hnot (hMC {90, 45, 45} htri)
    · -- θ ≤ 90 and 180 is not a multiple of θ: the set of triangles with no
          -- k·θ-angle is a nonempty cut-closed θ-avoiding set, so some triangle is a loss.
      let s : Multiset ℝ := ({θ / 2, θ / 2, 180 - θ} : Multiset ℝ)
      have htri : IsTriangle s := by
        dsimp only [s]
        refine ⟨?_, ?_, ?_⟩
        · simp
        · intro a ha
          rcases mem3 _ _ _ _ ha with (rfl | ha)
          · linarith [hθ0]
          · rcases ha with (rfl | rfl)
            · linarith [hθ0]
            · linarith [hθ180]
        · simp; ring
      have hL : ¬ HasKTheta θ s := by
        intro h
        obtain ⟨a, ha, k, hk, hkeq⟩ := h
        rcases mem3 _ _ _ _ ha with (rfl | ha)
        · -- a = θ/2: θ/2 = k·θ ⟹ k = 1/2, impossible for 0 < k : ℕ.
          have hk' : (k : ℝ) = 1 / 2 := by
            apply mul_left_cancel₀ (show θ ≠ 0 by linarith [hθ0])
            calc θ * (k : ℝ) = (k : ℝ) * θ := by ring
              _ = θ / 2 := hkeq.symm
              _ = θ * (1 / 2 : ℝ) := by ring
          have : (2 : ℕ) * k = 1 := by
            have : (2 : ℝ) * (k : ℝ) = 1 := by rw [hk']; norm_num
            exact_mod_cast this
          have : 1 ≤ k := by omega
          have : 2 ≤ (2 : ℕ) * k := by nlinarith
          omega
        · rcases ha with (rfl | rfl)
          · -- a = θ/2: same as above.
            have hk' : (k : ℝ) = 1 / 2 := by
              apply mul_left_cancel₀ (show θ ≠ 0 by linarith [hθ0])
              calc θ * (k : ℝ) = (k : ℝ) * θ := by ring
                _ = θ / 2 := hkeq.symm
                _ = θ * (1 / 2 : ℝ) := by ring
            have : (2 : ℕ) * k = 1 := by
              have : (2 : ℝ) * (k : ℝ) = 1 := by rw [hk']; norm_num
              exact_mod_cast this
            have : 1 ≤ k := by omega
            have : 2 ≤ (2 : ℕ) * k := by nlinarith
            omega
          · -- a = 180-θ: 180-θ = k·θ ⟹ 180 = (k+1)·θ, contradicting hnot180.
            have h180 : (180 : ℝ) = ((k + 1) : ℝ) * θ := by
              calc (180 : ℝ) = θ + (180 - θ) := by ring
                _ = θ + (k : ℝ) * θ := by rw [hkeq]
                _ = ((k + 1) : ℝ) * θ := by ring
            exfalso
            exact hnot180 (k + 1) (Nat.succ_pos k) (by simpa [Nat.cast_add] using h180)
      have hnot : ¬ MulanWins θ s :=
        barrier_not_wins (fun t => ¬ HasKTheta θ t)
          (fun s hS _ => no_ktheta_no_theta s hS)
          (fun s' L R hs' _hT hcut => ktheta_cut_closed hθ0 hnot180 s' L R hs' _hT hcut)
          cut_child_tri s hL htri
      exact hnot (hMC s htri)
  · -- (←) θ ∈ answer  ⇒  MulanCanGuarantee θ:  180 = m·θ for some m ≥ 2.
    intro h
    obtain ⟨m, hm2, hmθ⟩ := h   -- hm2 : 2 ≤ m, hmθ : (m : ℝ) * θ = 180
    by_cases hm3 : 3 ≤ m
    · -- m ≥ 3.  A triangle with a (k·θ)-angle is a win for 1 ≤ k ≤ m - 1:
          -- k = 1 is immediate; k ≥ 2 is a cut that descends to (k-1)·θ.
      have hP : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 →
          (∀ s : Multiset ℝ, IsTriangle s → HasAngle ((k : ℝ) * θ) s → MulanWins θ s) := by
        intro k
        induction' k with k' ih
        · -- k = 0: excluded by 1 ≤ k.
          intro hk1
          exfalso
          omega
        · -- k = k' + 1.
          intro hk1 hkml1
          by_cases hk0 : k' = 0
          · -- k = 1: a θ-angle wins immediately.
            subst hk0
            intro s _hT hth
            exact MulanWins.win (by simpa using hth)
          · -- k = k' + 1 ≥ 2: cut at the (k·θ)-angle; the left child has a ((k-1)·θ)-angle
            -- (induction hypothesis) and the right child has the θ-angle.
            have hk1' : 1 ≤ k' := by omega
            have hkml1' : k' ≤ m - 1 := by omega
            have ihk : ∀ s : Multiset ℝ, IsTriangle s → HasAngle ((k' : ℝ) * θ) s → MulanWins θ s :=
              ih hk1' hkml1'
            have hk2 : 2 ≤ k' + 1 := by omega
            intro s hT hth
            obtain ⟨t, hst⟩ := Multiset.exists_cons_of_mem hth
            have ht2 : t.card = 2 := by
              have h3 : s.card = 3 := hT.1
              rw [hst] at h3
              simp at h3
              omega
            obtain ⟨B, C, ht⟩ := Multiset.card_eq_two.mp ht2
            have hs : s = {((k' + 1 : ℕ) : ℝ) * θ, B, C} := by rw [hst, ht]; simp
            exact win_apex θ hθ0 (k' + 1) hk2 ihk s hT (((k' + 1 : ℕ) : ℝ) * θ) B C hs rfl
      -- Every triangle has an angle ≥ θ (else the sum would be < 3θ ≤ mθ = 180).
      have h_a : ∀ s : Multiset ℝ, IsTriangle s → ∃ A ∈ s, θ ≤ A := by
        intro s hT
        by_contra h
        obtain ⟨A, B, C, hs⟩ := Multiset.card_eq_three.mp hT.1
        have hltA : A < θ := by
          by_contra hna
          exact h ⟨A, by rw [hs]; exact Multiset.mem_cons.2 (Or.inl rfl), not_lt.mp hna⟩
        have hltB : B < θ := by
          by_contra hna
          exact h ⟨B, by rw [hs]; exact (mem23 A B C).1, not_lt.mp hna⟩
        have hltC : C < θ := by
          by_contra hna
          exact h ⟨C, by rw [hs]; exact (mem23 A B C).2, not_lt.mp hna⟩
        have hsum : s.sum = 180 := hT.2.2
        rw [hs] at hsum
        simp at hsum
        have hlt3 : A + B + C < 3 * θ := by
          calc A + B + C < θ + B + C := by linarith [hltA]
            _ < θ + θ + C := by linarith [hltB]
            _ < θ + θ + θ := by linarith [hltC]
            _ = 3 * θ := by ring
        have h3le : 3 * θ ≤ (m : ℝ) * θ := by
          have hm : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
          nlinarith [hm, hθ0]
        linarith [hsum, hlt3, h3le, hmθ]
      -- Main argument: take an angle A ≥ θ.  If A = n·θ we are done by hP; else cut
      -- with x = n·θ for some C < n·θ < C + A: the children then have an n·θ-angle
      -- and an (m-n)·θ-angle, both with 1 ≤ k ≤ m - 1.
      intro s hT
      obtain ⟨A, hAin, hAge⟩ := h_a s hT
      obtain ⟨t, hst⟩ := Multiset.exists_cons_of_mem hAin
      have ht2 : t.card = 2 := by
        have h3 : s.card = 3 := hT.1
        rw [hst] at h3
        simp at h3
        omega
      obtain ⟨B, C, ht⟩ := Multiset.card_eq_two.mp ht2
      have hs : s = {A, B, C} := by rw [hst, ht]; simp
      have hsum : A + B + C = 180 := by
        have h1 : s.sum = 180 := hT.2.2
        rw [hs] at h1
        simp at h1
        linarith
      have hB : 0 < B := by
        have : B ∈ s := by rw [hs]; exact (mem23 A B C).1
        exact hT.2.1 B this
      have hC : 0 < C := by
        have : C ∈ s := by rw [hs]; exact (mem23 A B C).2
        exact hT.2.1 C this
      by_cases hmult : ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) * θ = A
      · -- A = n·θ with 1 ≤ n ≤ m - 1: a win by hP.
        obtain ⟨n, hn1, hna⟩ := hmult
        have hA180 : A < 180 := by linarith [hsum, hB, hC]
        have hnl : n ≤ m - 1 := by
          have hnm : (n : ℝ) * θ < (m : ℝ) * θ := by rw [hna, hmθ]; exact hA180
          have hnnm : n < m := by
            by_contra h
            have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
            have hmn' : (m : ℝ) * θ ≤ (n : ℝ) * θ := by nlinarith [hθ0, hmn]
            linarith [hnm, hmn']
          omega
        exact hP n hn1 hnl s hT (by rw [hna]; exact hAin)
      · -- A is not a positive multiple of θ, so A > θ.
        have hAgeS : θ < A := by
          by_contra h
          have hAeq : A = θ := le_antisymm (not_lt.mp h) hAge
          exact hmult ⟨1, by norm_num, by rw [hAeq]; ring⟩
        obtain ⟨n, hn1, hnx1, hnx2⟩ := exists_mult_in_interval C θ A hC hθ0 hAgeS
        have hx2 : (n : ℝ) * θ < 180 - B := by
          have h180B : 180 - B = A + C := by linarith [hsum]
          rw [h180B]
          linarith [hnx2]
        let L : Multiset ℝ := ({B, (n : ℝ) * θ, 180 - B - (n : ℝ) * θ} : Multiset ℝ)
        let R : Multiset ℝ := ({C, 180 - (n : ℝ) * θ, (n : ℝ) * θ - C} : Multiset ℝ)
        have hcut : IsCut s L R := ⟨A, B, C, (n : ℝ) * θ, hs, hnx1, hx2, rfl, rfl⟩
        have hc := cut_child_tri s L R hT hcut
        have hnl : n ≤ m - 1 := by
          have hnm : (n : ℝ) * θ < (m : ℝ) * θ := by
            calc (n : ℝ) * θ < C + A := hnx2
              _ < 180 := by linarith [hsum, hB]
              _ = (m : ℝ) * θ := hmθ.symm
          have hnnm : n < m := by
            by_contra h
            have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
            have hmn' : (m : ℝ) * θ ≤ (n : ℝ) * θ := by nlinarith [hθ0, hmn]
            linarith [hnm, hmn']
          omega
        have hLmem : (n : ℝ) * θ ∈ L := by
          rw [show L = {B, (n : ℝ) * θ, 180 - B - (n : ℝ) * θ} by rfl]
          simp
        have hLwin : MulanWins θ L := hP n hn1 hnl L hc.1 hLmem
        have h180x : 180 - (n : ℝ) * θ = ((m - n : ℕ) : ℝ) * θ := by
          have hsub : (m : ℝ) - (n : ℝ) = ((m - n : ℕ) : ℝ) :=
            (Nat.cast_sub (by omega : n ≤ m)).symm
          calc 180 - (n : ℝ) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by rw [hmθ]
            _ = ((m : ℝ) - (n : ℝ)) * θ := by ring
            _ = ((m - n : ℕ) : ℝ) * θ := by rw [hsub]
        have hmn1 : 1 ≤ m - n := by omega
        have hmnn : m - n ≤ m - 1 := by omega
        have hRmem : ((m - n : ℕ) : ℝ) * θ ∈ R := by
          rw [show R = {C, 180 - (n : ℝ) * θ, (n : ℝ) * θ - C} by rfl, h180x]
          simp
        have hRwin : MulanWins θ R := hP (m - n) hmn1 hmnn R hc.2 hRmem
        exact MulanWins.move hcut hLwin hRwin
    · -- m = 2:  θ = 90 and 180 = 2·θ.  If θ ∉ s, cut at x = θ: since
          -- 180 - θ = θ, both children contain θ.
      intro s hT
      have hm2real : (2 : ℝ) * θ = 180 := by
        have hmeq2 : m = 2 := by omega
        have hmcast : (m : ℝ) = 2 := by exact_mod_cast hmeq2
        rw [← hmcast]
        exact hmθ
      by_cases hθin : θ ∈ s
      · exact MulanWins.win hθin
      · -- No angle is θ.
        by_cases hbig : ∃ a ∈ s, θ < a
        · -- An angle Ap > θ is the apex; the other two angles are < θ.
          obtain ⟨Ap, hApin, hApθ⟩ := hbig
          obtain ⟨t, hst⟩ := Multiset.exists_cons_of_mem hApin
          have ht2 : t.card = 2 := by
            have h3 : s.card = 3 := hT.1
            rw [hst] at h3
            simp at h3
            omega
          obtain ⟨B, C, ht⟩ := Multiset.card_eq_two.mp ht2
          have hs : s = {Ap, B, C} := by rw [hst, ht]; simp
          have hsum : Ap + B + C = 180 := by
            have h1 : s.sum = 180 := hT.2.2
            rw [hs] at h1
            simp at h1
            linarith
          have hB : 0 < B := by
            have : B ∈ s := by rw [hs]; exact (mem23 Ap B C).1
            exact hT.2.1 B this
          have hC : 0 < C := by
            have : C ∈ s := by rw [hs]; exact (mem23 Ap B C).2
            exact hT.2.1 C this
          have hBlt : B < θ := by
            by_contra h
            linarith [hsum, hm2real, hApθ, h, hC]
          have hClt : C < θ := by
            by_contra h
            linarith [hsum, hm2real, hApθ, h, hB]
          let L : Multiset ℝ := ({B, θ, 180 - B - θ} : Multiset ℝ)
          let R : Multiset ℝ := ({C, 180 - θ, θ - C} : Multiset ℝ)
          have hx2 : θ < 180 - B := by linarith [hm2real, hBlt]
          have hcut : IsCut s L R := ⟨Ap, B, C, θ, hs, hClt, hx2, rfl, rfl⟩
          have hLθ : θ ∈ L := by
            rw [show L = {B, θ, 180 - B - θ} by rfl]
            simp
          have hθ180 : θ = 180 - θ := by linarith [hm2real]
          have hRθ : θ ∈ R := by
            rw [show R = {C, 180 - θ, θ - C} by rfl]
            exact Multiset.mem_cons.2 (Or.inr (Multiset.mem_cons.2 (Or.inl hθ180)))
          exact MulanWins.move hcut (MulanWins.win hLθ) (MulanWins.win hRθ)
        · -- No angle is ≥ θ: every angle is < θ; cut at x = θ at any apex.
          obtain ⟨A, B, C, hs⟩ := Multiset.card_eq_three.mp hT.1
          have hBlt : B < θ := by
            by_contra h
            have hge : θ ≤ B := not_lt.mp h
            by_cases hb : B = θ
            · have hBmem : B ∈ s := by
                rw [hs]
                exact Multiset.mem_cons.2 (Or.inr (Multiset.mem_cons.2 (Or.inl rfl)))
              exact hθin (by rwa [hb] at hBmem)
            · have hlt : θ < B := lt_of_le_of_ne hge fun h => hb h.symm
              exact hbig ⟨B, by rw [hs]; exact (mem23 A B C).1, hlt⟩
          have hClt : C < θ := by
            by_contra h
            have hge : θ ≤ C := not_lt.mp h
            by_cases hc : C = θ
            · have hCmem : C ∈ s := by
                rw [hs]
                exact Multiset.mem_cons.2 (Or.inr (Multiset.mem_cons.2 (Or.inr (Multiset.mem_cons.2 (Or.inl rfl)))))
              exact hθin (by rwa [hc] at hCmem)
            · have hlt : θ < C := lt_of_le_of_ne hge fun h => hc h.symm
              exact hbig ⟨C, by rw [hs]; exact (mem23 A B C).2, hlt⟩
          let L : Multiset ℝ := ({B, θ, 180 - B - θ} : Multiset ℝ)
          let R : Multiset ℝ := ({C, 180 - θ, θ - C} : Multiset ℝ)
          have hx2 : θ < 180 - B := by linarith [hm2real, hBlt]
          have hcut : IsCut s L R := ⟨A, B, C, θ, hs, hClt, hx2, rfl, rfl⟩
          have hLθ : θ ∈ L := by
            rw [show L = {B, θ, 180 - B - θ} by rfl]
            simp
          have hθ180 : θ = 180 - θ := by linarith [hm2real]
          have hRθ : θ ∈ R := by
            rw [show R = {C, 180 - θ, θ - C} by rfl]
            exact Multiset.mem_cons.2 (Or.inr (Multiset.mem_cons.2 (Or.inl hθ180)))
          exact MulanWins.move hcut (MulanWins.win hLθ) (MulanWins.win hRθ)

end Submission.IMO2026P4
