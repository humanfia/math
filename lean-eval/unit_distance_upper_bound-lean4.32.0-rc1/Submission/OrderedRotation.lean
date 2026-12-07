import Submission.DefaultRotation

namespace Submission.OrderedRotation

open scoped Classical Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The linear order on a vertex star induced by a real-valued key on
oriented darts.  The only geometric obligation is injectivity of the key on
each star. -/
@[reducible] noncomputable def neighborOrder
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e)
    (v : V) :
    LinearOrder (G.neighborSet v) :=
  LinearOrder.lift'
    (fun w : G.neighborSet v => key ⟨(v, w.1), w.2⟩)
    (by
      intro w z hwz
      have hdart :
          (⟨(v, w.1), w.2⟩ : G.Dart) =
            ⟨(v, z.1), z.2⟩ :=
        hkey _ _ rfl hwz
      exact
        Subtype.ext <| congrArg (fun d : G.Dart => d.snd) hdart)

/-- Cycle the outgoing darts at `v` in increasing key order. -/
noncomputable def localRotation
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e)
    (v : V) :
    Equiv.Perm (G.neighborSet v) := by
  letI : LinearOrder (G.neighborSet v) :=
    neighborOrder G key hkey v
  exact
    ((Finset.univ : Finset (G.neighborSet v)).sort).formPerm

lemma localRotation_sameCycle
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e)
    (v : V) (x y : G.neighborSet v) :
    (localRotation G key hkey v).SameCycle x y := by
  classical
  letI : LinearOrder (G.neighborSet v) :=
    neighborOrder G key hkey v
  by_cases hxy : x = y
  · exact hxy.sameCycle _
  let l := (Finset.univ : Finset (G.neighborSet v)).sort
  have hl : l.Nodup := Finset.sort_nodup _ _
  have hx : x ∈ l := by simp [l]
  have hy : y ∈ l := by simp [l]
  have hlen : 2 ≤ l.length := by
    have hcard : 1 < #(Finset.univ : Finset (G.neighborSet v)) :=
      Finset.one_lt_card_iff.2
        ⟨x, y, Finset.mem_univ _, Finset.mem_univ _, hxy⟩
    have hlength :
        l.length = #(Finset.univ : Finset (G.neighborSet v)) := by
      simp [l]
    omega
  exact
    (List.isCycle_formPerm hl hlen).sameCycle
      ((List.formPerm_apply_mem_ne_self_iff l hl x hx).2 hlen)
      ((List.formPerm_apply_mem_ne_self_iff l hl y hy).2 hlen)

/-- No star element lies strictly between an element and its cyclic
successor in the key-induced local rotation. -/
lemma not_mem_Ioo_localRotation
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e)
    (v : V) (x z : G.neighborSet v) :
    letI : LinearOrder (G.neighborSet v) :=
      neighborOrder G key hkey v
    z ∉ Set.Ioo x (localRotation G key hkey v x) := by
  classical
  letI : LinearOrder (G.neighborSet v) :=
    neighborOrder G key hkey v
  let l := (Finset.univ : Finset (G.neighborSet v)).sort
  have hl : l.Nodup := Finset.sort_nodup _ _
  have hsorted : l.SortedLT :=
    Finset.sortedLT_sort _
  have hx : x ∈ l := by simp [l]
  have hz : z ∈ l := by simp [l]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  have hlen : 0 < l.length := Nat.zero_lt_of_lt hi
  let m := (i + 1) % l.length
  have hm : m < l.length := by
    exact Nat.mod_lt _ hlen
  have hrotate :
      localRotation G key hkey v l[i] = l[m] := by
    change l.formPerm l[i] = l[m]
    simpa [m] using
      List.formPerm_apply_getElem l hl i hi
  rw [hrotate]
  intro hbetween
  have hij : i < j :=
    hsorted.getElem_lt_getElem_iff.mp hbetween.1
  have hjm : j < m :=
    hsorted.getElem_lt_getElem_iff.mp hbetween.2
  by_cases hsucc : i + 1 < l.length
  · have hmEq : m = i + 1 := by
      exact Nat.mod_eq_of_lt hsucc
    omega
  · have hlast : i + 1 = l.length := by
      omega
    have hmZero : m = 0 := by
      dsimp [m]
      rw [hlast, Nat.mod_self]
    omega

/-- A cyclic successor either lies strictly later in the key order, or
wraps from the greatest star element to the least one. -/
lemma localRotation_order_spec
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e)
    (v : V) (x : G.neighborSet v) :
    letI : LinearOrder (G.neighborSet v) :=
      neighborOrder G key hkey v
    x < localRotation G key hkey v x ∨
      ((∀ z, z ≤ x) ∧
        ∀ z, localRotation G key hkey v x ≤ z) := by
  classical
  letI : LinearOrder (G.neighborSet v) :=
    neighborOrder G key hkey v
  let l := (Finset.univ : Finset (G.neighborSet v)).sort
  have hl : l.Nodup := Finset.sort_nodup _ _
  have hsorted : l.SortedLT :=
    Finset.sortedLT_sort _
  have hx : x ∈ l := by simp [l]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hlen : 0 < l.length := Nat.zero_lt_of_lt hi
  let m := (i + 1) % l.length
  have hm : m < l.length := Nat.mod_lt _ hlen
  have hrotate :
      localRotation G key hkey v l[i] = l[m] := by
    change l.formPerm l[i] = l[m]
    simpa [m] using
      List.formPerm_apply_getElem l hl i hi
  rw [hrotate]
  by_cases hsucc : i + 1 < l.length
  · left
    have hmEq : m = i + 1 := Nat.mod_eq_of_lt hsucc
    exact
      hsorted.getElem_lt_getElem_iff.mpr
        (by omega)
  · right
    have hlast : i + 1 = l.length := by
      omega
    have hmZero : m = 0 := by
      dsimp [m]
      rw [hlast, Nat.mod_self]
    constructor
    · intro z
      have hz : z ∈ l := by simp [l]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      by_cases hji : j = i
      · subst j
        exact le_rfl
      · have hji' : j < i := by
          omega
        exact
          (hsorted.getElem_lt_getElem_iff.mpr hji').le
    · intro z
      have hz : z ∈ l := by simp [l]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      by_cases hj0 : j = 0
      · subst j
        simpa only [hmZero] using
          (le_rfl : l[0] ≤ l[0])
      · have hj0' : 0 < j := Nat.pos_of_ne_zero hj0
        simpa only [hmZero] using
          (hsorted.getElem_lt_getElem_iff.mpr hj0').le

/-- The disjoint product of the key-induced rotations of all vertex stars. -/
noncomputable def sigmaRotation
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e) :
    Equiv.Perm (Σ v : V, G.neighborSet v) :=
  Equiv.Perm.sigmaCongrRight fun v => localRotation G key hkey v

/-- The key-induced permutation of all oriented darts. -/
noncomputable def rotation
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e) :
    Equiv.Perm G.Dart :=
  (Submission.DefaultRotation.dartSigmaEquiv G).permCongr
    (sigmaRotation G key hkey)

@[simp]
lemma rotation_apply
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e)
    (d : G.Dart) :
    rotation G key hkey d =
      ⟨(d.fst,
          (localRotation G key hkey d.fst ⟨d.snd, d.adj⟩).1),
        (localRotation G key hkey d.fst ⟨d.snd, d.adj⟩).2⟩ :=
  rfl

lemma rotation_fst
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e)
    (d : G.Dart) :
    (rotation G key hkey d).fst = d.fst :=
  rfl

lemma sameCycle_rotation_of_fst_eq
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e)
    (d e : G.Dart) (hde : d.fst = e.fst) :
    (rotation G key hkey).SameCycle d e := by
  let x : G.neighborSet d.fst := ⟨d.snd, d.adj⟩
  let y : G.neighborSet d.fst :=
    ⟨e.snd, hde.symm ▸ e.adj⟩
  have hlocal :
      (localRotation G key hkey d.fst).SameCycle x y :=
    localRotation_sameCycle G key hkey d.fst x y
  obtain ⟨n, hn⟩ := hlocal.exists_nat_pow_eq
  refine ⟨(n : ℤ), ?_⟩
  have hpow : ∀ m : ℕ,
      ((rotation G key hkey) ^ m) d =
        Submission.DefaultRotation.dartSigmaEquiv G
          ⟨d.fst, (localRotation G key hkey d.fst ^ m) x⟩ := by
    intro m
    induction m with
    | zero =>
        rfl
    | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        rw [pow_succ', Equiv.Perm.mul_apply]
        rfl
  rw [zpow_natCast, hpow n, hn]
  apply SimpleGraph.Dart.ext
  simp [Submission.DefaultRotation.dartSigmaEquiv, y, hde]

/-- Every key which is injective on each star determines a rotation
system. -/
noncomputable def system
    (key : G.Dart → ℝ)
    (hkey : ∀ d e : G.Dart, d.fst = e.fst → key d = key e → d = e) :
    Submission.ForestRotation.RotationSystem G where
  rotation := rotation G key hkey
  fst_rotation := rotation_fst G key hkey
  sameCycle_of_fst_eq := sameCycle_rotation_of_fst_eq G key hkey

end Submission.OrderedRotation
