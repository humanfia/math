import Submission.ForestContour

namespace Submission.ContourSplit

open scoped Classical

variable {α : Type*}

noncomputable section

local instance : DecidableEq α := Classical.decEq α

lemma sameCycle_iff_orbitRootIndex_eq [Fintype α]
    (f : Equiv.Perm α) (x y : α) :
    f.SameCycle x y ↔
      Submission.ForestContour.orbitRootIndex f x =
        Submission.ForestContour.orbitRootIndex f y := by
  constructor
  · exact Submission.ForestContour.orbitRootIndex_eq_of_sameCycle f
  · intro h
    have hroot :
        Submission.ForestContour.orbitRoot f x =
          Submission.ForestContour.orbitRoot f y := by
      simp only [Submission.ForestContour.orbitRoot, h]
    exact
      (Submission.ForestContour.orbitRoot_sameCycle f x).symm.trans <|
        hroot ▸ Submission.ForestContour.orbitRoot_sameCycle f y

lemma orbitLinearOrder_lt_iff_orbitRank_lt [Fintype α]
    (f : Equiv.Perm α) {x y : α} (hxy : f.SameCycle x y) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    x < y ↔
      Submission.ForestContour.orbitRank f x <
        Submission.ForestContour.orbitRank f y := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  change
    toLex
          (Submission.ForestContour.orbitRootIndex f x,
            Submission.ForestContour.orbitRank f x) <
        toLex
          (Submission.ForestContour.orbitRootIndex f y,
            Submission.ForestContour.orbitRank f y) ↔
      _
  rw [Prod.Lex.toLex_lt_toLex,
    Submission.ForestContour.orbitRootIndex_eq_of_sameCycle f hxy]
  simp

lemma orbitLinearOrder_le_iff_orbitRank_le [Fintype α]
    (f : Equiv.Perm α) {x y : α} (hxy : f.SameCycle x y) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    x ≤ y ↔
      Submission.ForestContour.orbitRank f x ≤
        Submission.ForestContour.orbitRank f y := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  change
    toLex
          (Submission.ForestContour.orbitRootIndex f x,
            Submission.ForestContour.orbitRank f x) ≤
        toLex
          (Submission.ForestContour.orbitRootIndex f y,
            Submission.ForestContour.orbitRank f y) ↔
      _
  rw [Prod.Lex.toLex_le_toLex,
    Submission.ForestContour.orbitRootIndex_eq_of_sameCycle f hxy]
  simp

lemma sameCycle_of_orbitLinearOrder_between [Fintype α]
    (f : Equiv.Perm α) {a b x : α} (hab : f.SameCycle a b) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    a < x → x < b → f.SameCycle a x := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  intro hax hxb
  have hax' :
      Submission.ForestContour.orbitRootIndex f a ≤
        Submission.ForestContour.orbitRootIndex f x := by
    change
      toLex
            (Submission.ForestContour.orbitRootIndex f a,
              Submission.ForestContour.orbitRank f a) <
          toLex
            (Submission.ForestContour.orbitRootIndex f x,
              Submission.ForestContour.orbitRank f x)
      at hax
    exact (Prod.Lex.toLex_lt_toLex'.1 hax).1
  have hxb' :
      Submission.ForestContour.orbitRootIndex f x ≤
        Submission.ForestContour.orbitRootIndex f b := by
    change
      toLex
            (Submission.ForestContour.orbitRootIndex f x,
              Submission.ForestContour.orbitRank f x) <
          toLex
            (Submission.ForestContour.orbitRootIndex f b,
              Submission.ForestContour.orbitRank f b)
      at hxb
    exact (Prod.Lex.toLex_lt_toLex'.1 hxb).1
  apply (sameCycle_iff_orbitRootIndex_eq f a x).2
  exact le_antisymm hax' <| by
    rw [Submission.ForestContour.orbitRootIndex_eq_of_sameCycle f hab]
    exact hxb'

lemma orbitRank_lt_minimalPeriod [Fintype α]
    (f : Equiv.Perm α) (x : α) :
    Submission.ForestContour.orbitRank f x <
      Function.minimalPeriod (f : α → α)
        (Submission.ForestContour.orbitRoot f x) := by
  let r := Submission.ForestContour.orbitRoot f x
  let n := Submission.ForestContour.orbitRank f x
  let p := Function.minimalPeriod (f : α → α) r
  have hrPeriodic : r ∈ Function.periodicPts (f : α → α) :=
    f.injective.mem_periodicPts r
  have hp : 0 < p :=
    Function.minimalPeriod_pos_of_mem_periodicPts hrPeriodic
  have hn :
      f^[n] r = x := by
    simpa [f.iterate_eq_pow, r, n] using
      Submission.ForestContour.pow_orbitRank_orbitRoot f x
  have hmod :
      f^[n % p] r = x := by
    calc
      f^[n % p] r = f^[n] r :=
        Function.iterate_mod_minimalPeriod_eq
      _ = x := hn
  have hmodPow :
      (f ^ (n % p)) r = x := by
    simpa only [f.iterate_eq_pow] using hmod
  have hle : n ≤ n % p := by
    apply Nat.find_min'
      (Submission.ForestContour.orbitRoot_sameCycle f x).exists_nat_pow_eq
    simpa only [r, n, p] using hmodPow
  have hmodle : n % p ≤ n := Nat.mod_le _ _
  have heq : n = n % p := le_antisymm hle hmodle
  have hnlt : n < p := by
    rw [heq]
    exact Nat.mod_lt _ hp
  simpa [n, p] using hnlt

lemma orbitRank_apply [Fintype α]
    (f : Equiv.Perm α) (x : α) :
    let p :=
      Function.minimalPeriod (f : α → α)
        (Submission.ForestContour.orbitRoot f x)
    Submission.ForestContour.orbitRank f (f x) =
      (Submission.ForestContour.orbitRank f x + 1) % p := by
  dsimp only
  let r := Submission.ForestContour.orbitRoot f x
  let n := Submission.ForestContour.orbitRank f x
  let m := Submission.ForestContour.orbitRank f (f x)
  let p := Function.minimalPeriod (f : α → α) r
  have hcycle : f.SameCycle x (f x) :=
    Equiv.Perm.sameCycle_apply_right.2 Equiv.Perm.SameCycle.rfl
  have hroot :
      Submission.ForestContour.orbitRoot f (f x) = r := by
    simpa [r] using
      (Submission.ForestContour.orbitRoot_eq_of_sameCycle f hcycle).symm
  have hrPeriodic : r ∈ Function.periodicPts (f : α → α) :=
    f.injective.mem_periodicPts r
  have hp : 0 < p :=
    Function.minimalPeriod_pos_of_mem_periodicPts hrPeriodic
  have hmLt : m < p := by
    have :=
      orbitRank_lt_minimalPeriod f (f x)
    simpa [m, p, hroot] using this
  have hmodLt : (n + 1) % p < p :=
    Nat.mod_lt _ hp
  apply
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      hmLt hmodLt).1
  have hmValue : f^[m] r = f x := by
    simpa [f.iterate_eq_pow, m, hroot, r] using
      Submission.ForestContour.pow_orbitRank_orbitRoot f (f x)
  have hnValue : f^[n] r = x := by
    simpa [f.iterate_eq_pow, n, r] using
      Submission.ForestContour.pow_orbitRank_orbitRoot f x
  calc
    f^[m] r = f x := hmValue
    _ = f^[n + 1] r := by
      rw [Function.iterate_succ_apply', hnValue]
    _ = f^[(n + 1) % p] r :=
      (Function.iterate_mod_minimalPeriod_eq).symm

private lemma cyclicSucc_mem_Ioc_iff
    {p a b x : ℕ} (hp : 0 < p) (hab : a < b)
    (hb : b < p) (hx : x < p) (hxa : x ≠ a) (hxb : x ≠ b) :
    (a < (x + 1) % p ∧ (x + 1) % p ≤ b) ↔
      (a < x ∧ x ≤ b) := by
  by_cases hnext : x + 1 < p
  · rw [Nat.mod_eq_of_lt hnext]
    omega
  · have hnextEq : x + 1 = p := by omega
    rw [hnextEq, Nat.mod_self]
    omega

lemma sameCycle_mul_swap_preserves_Ioc [Fintype α]
    (f : Equiv.Perm α) {a b x y : α}
    (hab : f.SameCycle a b) (hax : f.SameCycle a x)
    (hxy : (f * Equiv.swap a b).SameCycle x y) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    a < b →
      ((a < x ∧ x ≤ b) ↔ (a < y ∧ y ≤ b)) := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  intro halt
  let g := f * Equiv.swap a b
  let p :=
    Function.minimalPeriod (f : α → α)
      (Submission.ForestContour.orbitRoot f a)
  have hperiod {z : α} (haz : f.SameCycle a z) :
      Function.minimalPeriod (f : α → α)
          (Submission.ForestContour.orbitRoot f z) =
        p := by
    rw [← Submission.ForestContour.orbitRoot_eq_of_sameCycle f haz]
  have hp : 0 < p := by
    exact Function.minimalPeriod_pos_of_mem_periodicPts
      (f.injective.mem_periodicPts
        (Submission.ForestContour.orbitRoot f a))
  have habRank :
      Submission.ForestContour.orbitRank f a <
        Submission.ForestContour.orbitRank f b :=
    (orbitLinearOrder_lt_iff_orbitRank_lt f hab).1 halt
  have hbPeriod :
      Submission.ForestContour.orbitRank f b < p := by
    simpa [p,
      Submission.ForestContour.orbitRoot_eq_of_sameCycle f hab] using
      orbitRank_lt_minimalPeriod f b
  have hstepCycle :
      ∀ z, f.SameCycle a z → f.SameCycle a (g z) := by
    intro z haz
    by_cases hza : z = a
    · subst z
      have hgb : g a = f b := by simp [g]
      rw [hgb]
      exact hab.trans
        (Equiv.Perm.sameCycle_apply_right.2
          Equiv.Perm.SameCycle.rfl)
    · by_cases hzb : z = b
      · subst z
        have hga : g b = f a := by simp [g]
        rw [hga]
        exact
          Equiv.Perm.sameCycle_apply_right.2
            Equiv.Perm.SameCycle.rfl
      · have hgz : g z = f z := by
          simp [g, Equiv.swap_apply_of_ne_of_ne hza hzb]
        rw [hgz]
        exact haz.trans
          (Equiv.Perm.sameCycle_apply_right.2
            Equiv.Perm.SameCycle.rfl)
  have hstep :
      ∀ z, f.SameCycle a z →
        ((a < z ∧ z ≤ b) ↔ (a < g z ∧ g z ≤ b)) := by
    intro z haz
    have hzbCycle : f.SameCycle z b := haz.symm.trans hab
    have hgzCycle := hstepCycle z haz
    have hgbCycle : f.SameCycle (g z) b :=
      hgzCycle.symm.trans hab
    rw [orbitLinearOrder_lt_iff_orbitRank_lt f haz,
      orbitLinearOrder_le_iff_orbitRank_le f hzbCycle,
      orbitLinearOrder_lt_iff_orbitRank_lt f hgzCycle,
      orbitLinearOrder_le_iff_orbitRank_le f hgbCycle]
    by_cases hza : z = a
    · subst z
      have hga : g a = f b := by simp [g]
      rw [hga, orbitRank_apply, hperiod hab]
      by_cases hwrap :
          Submission.ForestContour.orbitRank f b + 1 < p
      · rw [Nat.mod_eq_of_lt hwrap]
        omega
      · have hwrapEq :
            Submission.ForestContour.orbitRank f b + 1 = p := by
          omega
        rw [hwrapEq, Nat.mod_self]
        omega
    · by_cases hzb : z = b
      · subst z
        have hgb : g b = f a := by simp [g]
        rw [hgb, orbitRank_apply]
        change
          (Submission.ForestContour.orbitRank f a <
                Submission.ForestContour.orbitRank f b ∧
              Submission.ForestContour.orbitRank f b ≤
                Submission.ForestContour.orbitRank f b) ↔
            (Submission.ForestContour.orbitRank f a <
                (Submission.ForestContour.orbitRank f a + 1) % p ∧
              (Submission.ForestContour.orbitRank f a + 1) % p ≤
                Submission.ForestContour.orbitRank f b)
        have haNext :
            Submission.ForestContour.orbitRank f a + 1 < p := by
          omega
        rw [Nat.mod_eq_of_lt haNext]
        omega
      · have hgz : g z = f z := by
          simp [g, Equiv.swap_apply_of_ne_of_ne hza hzb]
        rw [hgz, orbitRank_apply, hperiod haz]
        have hzPeriod :
            Submission.ForestContour.orbitRank f z < p := by
          simpa [p,
            Submission.ForestContour.orbitRoot_eq_of_sameCycle f haz] using
            orbitRank_lt_minimalPeriod f z
        exact
          (cyclicSucc_mem_Ioc_iff hp habRank hbPeriod hzPeriod
            (fun h => hza <|
              Submission.ForestContour.orbitKey_injective f <| by
                exact congrArg toLex <| Prod.ext
                  (Submission.ForestContour.orbitRootIndex_eq_of_sameCycle
                    f haz.symm)
                  h)
            (fun h => hzb <|
              Submission.ForestContour.orbitKey_injective f <| by
                exact congrArg toLex <| Prod.ext
                  (Submission.ForestContour.orbitRootIndex_eq_of_sameCycle
                    f hzbCycle)
                  h)).symm
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  have hcycles :
      ∀ m : ℕ, f.SameCycle a ((g ^ m) x) := by
    intro m
    induction m with
    | zero => simpa using hax
    | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hstepCycle ((g ^ m) x) ih
  have hinvariant :
      ∀ m : ℕ,
        ((a < x ∧ x ≤ b) ↔
          (a < (g ^ m) x ∧ (g ^ m) x ≤ b)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ← hstep _ (hcycles m)]
        exact ih
  have := hinvariant n
  rw [← hn]
  exact this

/-- Cutting one permutation orbit at two ordered, distinct entries really
separates those two entries. -/
lemma not_sameCycle_mul_swap_left_right [Fintype α]
    (f : Equiv.Perm α) {a b : α}
    (hab : f.SameCycle a b) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    a < b →
      ¬(f * Equiv.swap a b).SameCycle a b := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  intro habOrder hsplit
  have hinvariant :=
    sameCycle_mul_swap_preserves_Ioc f hab
      (Equiv.Perm.SameCycle.rfl : f.SameCycle a a)
      hsplit habOrder
  have hbInside : a < b ∧ b ≤ b :=
    ⟨habOrder, le_rfl⟩
  have haInside : a < a ∧ a ≤ b :=
    hinvariant.mpr hbInside
  exact (lt_irrefl a) haInside.1

/-- Splitting one orbit leaves every other orbit unchanged. -/
lemma sameCycle_mul_swap_of_disjoint_cycle [Fintype α]
    (f : Equiv.Perm α) {a b x y : α}
    (hab : f.SameCycle a b) (hax : ¬f.SameCycle a x)
    (hxy : f.SameCycle x y) :
    (f * Equiv.swap a b).SameCycle x y := by
  let g := f * Equiv.swap a b
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  have hpow : ∀ m : ℕ, (g ^ m) x = (f ^ m) x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply, ih]
        have hcycle :
            f.SameCycle x ((f ^ m) x) :=
          ⟨(m : ℤ), by rw [zpow_natCast]⟩
        have hneA : (f ^ m) x ≠ a := by
          intro h
          apply hax
          exact (hcycle.trans (h.sameCycle f)).symm
        have hneB : (f ^ m) x ≠ b := by
          intro h
          apply hax
          exact hab.trans (hcycle.trans (h.sameCycle f)).symm
        change
          f (Equiv.swap a b ((f ^ m) x)) =
            f ((f ^ m) x)
        rw [Equiv.swap_apply_of_ne_of_ne hneA hneB]
  refine ⟨(n : ℤ), ?_⟩
  rw [zpow_natCast, hpow n, hn]

/-- After cutting one orbit at `a` and `b`, two points on the original
orbit remain together whenever they lie on the same side of the cut. -/
lemma sameCycle_mul_swap_of_same_interval_status [Fintype α]
    (f : Equiv.Perm α) {a b x y : α}
    (hab : f.SameCycle a b)
    (hax : f.SameCycle a x) (hay : f.SameCycle a y) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    a < b →
      ((a < x ∧ x ≤ b) ↔ (a < y ∧ y ≤ b)) →
      (f * Equiv.swap a b).SameCycle x y := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  intro halt hside
  let g := f * Equiv.swap a b
  let inside : α → Prop := fun z => a < z ∧ z ≤ b
  have hinvariant {u v : α}
      (hau : f.SameCycle a u) (huv : g.SameCycle u v) :
      inside u ↔ inside v := by
    simpa [g, inside] using
      sameCycle_mul_swap_preserves_Ioc f hab hau huv halt
  have haOutside : ¬inside a := by
    simp [inside]
  have hbInside : inside b :=
    ⟨halt, le_rfl⟩
  have habSplit : ¬g.SameCycle a b := by
    intro habg
    exact haOutside
      ((hinvariant Equiv.Perm.SameCycle.rfl habg).2 hbInside)
  have hrecover : g * Equiv.swap a b = f := by
    simp [g, mul_assoc]
  have hfxy : f.SameCycle x y :=
    hax.symm.trans hay
  have hjoined :
      (g * Equiv.swap a b).SameCycle x y := by
    rw [hrecover]
    exact hfxy
  rcases
      (Submission.ForestRotation.sameCycle_mul_swap_iff
        g habSplit).1 hjoined with
    hxy | hxy | hxy
  · exact hxy
  · have hxOutside : ¬inside x := by
      intro hxInside
      exact haOutside
        ((hinvariant hax hxy.1).1 hxInside)
    have hyInside : inside y :=
      (hinvariant hab hxy.2).1 hbInside
    exact False.elim (hxOutside (hside.2 hyInside))
  · have hxInside : inside x :=
      (hinvariant hax hxy.1).2 hbInside
    have hyOutside : ¬inside y := by
      intro hyInside
      exact haOutside
        ((hinvariant Equiv.Perm.SameCycle.rfl hxy.2).2 hyInside)
    exact False.elim (hyOutside (hside.1 hxInside))

/-- The cycle containing the left cut endpoint is exactly the outside of
the corresponding half-open cyclic interval. -/
lemma sameCycle_mul_swap_left_iff_not_Ioc [Fintype α]
    (f : Equiv.Perm α) {a b x : α}
    (hab : f.SameCycle a b) (hax : f.SameCycle a x) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    a < b →
      ((f * Equiv.swap a b).SameCycle a x ↔
        ¬(a < x ∧ x ≤ b)) := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  intro halt
  constructor
  · intro hsplit hxInside
    have hinvariant :=
      sameCycle_mul_swap_preserves_Ioc f hab
        (Equiv.Perm.SameCycle.rfl : f.SameCycle a a)
        hsplit halt
    exact (lt_irrefl a) (hinvariant.mpr hxInside).1
  · intro hxOutside
    apply
      sameCycle_mul_swap_of_same_interval_status
        f hab
        (Equiv.Perm.SameCycle.rfl : f.SameCycle a a)
        hax halt
    simpa only [lt_self_iff_false, false_and, false_iff] using
      hxOutside

/-- The cycle containing the right cut endpoint is exactly the inside of
the corresponding half-open cyclic interval. -/
lemma sameCycle_mul_swap_right_iff_Ioc [Fintype α]
    (f : Equiv.Perm α) {a b x : α}
    (hab : f.SameCycle a b) (hax : f.SameCycle a x) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    a < b →
      ((f * Equiv.swap a b).SameCycle b x ↔
        a < x ∧ x ≤ b) := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  intro halt
  have hbInside : a < b ∧ b ≤ b := ⟨halt, le_rfl⟩
  constructor
  · intro hsplit
    exact
      (sameCycle_mul_swap_preserves_Ioc f hab hab hsplit halt).mp
        hbInside
  · intro hxInside
    apply
      sameCycle_mul_swap_of_same_interval_status
        f hab hab hax halt
    exact iff_of_true hbInside hxInside

/-- Cutting one permutation orbit at the endpoints of a chord separates
the endpoints of every alternating chord. -/
lemma not_sameCycle_mul_swap_of_crosses [Fintype α]
    (f : Equiv.Perm α) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    ∀ (e q : Submission.Noninterlacing.Chord α),
      f.SameCycle e.lo e.hi →
      Submission.Noninterlacing.Crosses e q →
      ¬(f * Equiv.swap e.lo e.hi).SameCycle q.lo q.hi := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  intro e q he hcross
  have heOrder : e.lo < e.hi := e.lo_lt_hi
  rcases hcross with hcross | hcross
  · have hsame : f.SameCycle e.lo q.lo :=
      sameCycle_of_orbitLinearOrder_between f he
        hcross.1 hcross.2.1
    intro hcycle
    have hpreserve :=
      sameCycle_mul_swap_preserves_Ioc f he hsame hcycle heOrder
    have hlo : e.lo < q.lo ∧ q.lo ≤ e.hi :=
      ⟨hcross.1, hcross.2.1.le⟩
    have hhi : ¬(e.lo < q.hi ∧ q.hi ≤ e.hi) := by
      intro h
      exact (not_lt_of_ge h.2) hcross.2.2
    exact hhi (hpreserve.mp hlo)
  · have hsame : f.SameCycle e.lo q.hi :=
      sameCycle_of_orbitLinearOrder_between f he
        hcross.2.1 hcross.2.2
    intro hbad
    have hpreserve :=
      sameCycle_mul_swap_preserves_Ioc f he hsame hbad.symm heOrder
    have hhi : e.lo < q.hi ∧ q.hi ≤ e.hi :=
      ⟨hcross.2.1, hcross.2.2.le⟩
    have hlo : ¬(e.lo < q.lo ∧ q.lo ≤ e.hi) := by
      intro h
      exact (not_lt_of_ge hcross.1.le) h.1
    exact hlo (hpreserve.mp hhi)

/-- Conversely, a chord whose distinct endpoints do not alternate with the
cutting chord remains in one of the two resulting cycles. -/
lemma sameCycle_mul_swap_of_not_crosses [Fintype α]
    (f : Equiv.Perm α) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    ∀ (e q : Submission.Noninterlacing.Chord α),
      f.SameCycle e.lo e.hi →
      f.SameCycle e.lo q.lo →
      f.SameCycle q.lo q.hi →
      q.lo ≠ e.lo →
      q.lo ≠ e.hi →
      q.hi ≠ e.hi →
      ¬Submission.Noninterlacing.Crosses e q →
      (f * Equiv.swap e.lo e.hi).SameCycle q.lo q.hi := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  intro e q he heq hq hqlo_elo hqlo_ehi hqhi_ehi hnot
  have hinter :
      (q.lo ∈ Submission.Noninterlacing.interior e) ↔
        q.hi ∈ Submission.Noninterlacing.interior e := by
    have hcrossIff :=
      Submission.Noninterlacing.crosses_iff_one_endpoint_mem_interior
        hqlo_elo hqhi_ehi
    constructor
    · intro hlo
      by_contra hhi
      exact hnot (hcrossIff.2 (Or.inl ⟨hlo, hhi⟩))
    · intro hhi
      by_contra hlo
      exact hnot (hcrossIff.2 (Or.inr ⟨hlo, hhi⟩))
  have hloStatus :
      (e.lo < q.lo ∧ q.lo ≤ e.hi) ↔
        q.lo ∈ Submission.Noninterlacing.interior e := by
    rw [Submission.Noninterlacing.mem_interior]
    constructor
    · intro h
      exact ⟨h.1, lt_of_le_of_ne h.2 hqlo_ehi⟩
    · intro h
      exact ⟨h.1, h.2.le⟩
  have hhiStatus :
      (e.lo < q.hi ∧ q.hi ≤ e.hi) ↔
        q.hi ∈ Submission.Noninterlacing.interior e := by
    rw [Submission.Noninterlacing.mem_interior]
    constructor
    · intro h
      exact ⟨h.1, lt_of_le_of_ne h.2 hqhi_ehi⟩
    · intro h
      exact ⟨h.1, h.2.le⟩
  apply
    sameCycle_mul_swap_of_same_interval_status
      f he heq (heq.trans hq) e.lo_lt_hi
  exact hloStatus.trans (hinter.trans hhiStatus.symm)

end

end Submission.ContourSplit
