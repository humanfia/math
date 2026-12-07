import Submission.RadicalFlag
import Submission.Whitehead

noncomputable section

namespace Submission.LeviExtension

universe u

variable {K L H : Type u} [Field K] [LieRing L] [LieAlgebra K L]
  [LieRing H] [LieAlgebra K H]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A surjective Lie homomorphism with solvable kernel and target has solvable source. -/
theorem isSolvable_of_surjective_of_solvable_ker
    {Q : Type u} [LieRing Q] [LieAlgebra K Q]
    (f : L →ₗ⁅K⁆ Q) (hf : Function.Surjective f)
    [LieAlgebra.IsSolvable f.ker] [LieAlgebra.IsSolvable Q] :
    LieAlgebra.IsSolvable L := by
  obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable K Q
  have hDnle : LieAlgebra.derivedSeries K L n ≤ f.ker := by
    intro x hx
    rw [LieHom.mem_ker]
    have hfx : f x ∈ (LieAlgebra.derivedSeries K L n).map f :=
      LieIdeal.mem_map hx
    rw [LieIdeal.derivedSeries_map_eq n hf, hn] at hfx
    simpa using hfx
  let D := LieAlgebra.derivedSeries K L n
  letI : LieAlgebra.IsSolvable D :=
    LieAlgebra.le_solvable_ideal_solvable hDnle inferInstance
  obtain ⟨m, hm⟩ := LieAlgebra.IsSolvable.solvable K D
  apply LieAlgebra.IsSolvable.mk (R := K) (L := L) (k := n + m)
  rw [LieAlgebra.derivedSeries_def, add_comm,
    LieAlgebra.derivedSeriesOfIdeal_add]
  change LieAlgebra.derivedSeriesOfIdeal K L m D = ⊥
  exact (LieIdeal.derivedSeries_eq_bot_iff D m).mp hm

/-- The radical commutes with a surjection whose kernel lies in the source radical. -/
theorem radical_map_eq_of_surjective {Q : Type u} [LieRing Q] [LieAlgebra K Q]
    [FiniteDimensional K L] [FiniteDimensional K Q]
    (f : L →ₗ⁅K⁆ Q) (hf : Function.Surjective f)
    (hker : f.ker ≤ LieAlgebra.radical K L) :
    (LieAlgebra.radical K L).map f = LieAlgebra.radical K Q := by
  let R := LieAlgebra.radical K L
  let RQ := LieAlgebra.radical K Q
  let fR : R →ₗ⁅K⁆ R.map f :=
    { toFun := fun x ↦ ⟨f x, LieIdeal.mem_map x.property⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp
      map_lie' := by intros; ext; simp }
  have hfR : Function.Surjective fR := by
    intro y
    obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective hf y.property
    exact ⟨x, Subtype.ext hx⟩
  letI : LieAlgebra.IsSolvable (R.map f) :=
    hfR.lieAlgebra_isSolvable
  apply le_antisymm
  · exact (LieAlgebra.LieIdeal.solvable_iff_le_radical K Q (R.map f)).mp inferInstance
  · let P := RQ.comap f
    let g : P →ₗ⁅K⁆ RQ :=
      { toFun := fun x ↦ ⟨f x, x.property⟩
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp
        map_lie' := by intros; ext; simp }
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨x, hx⟩ := hf (y : Q)
      refine ⟨⟨x, ?_⟩, ?_⟩
      · change f x ∈ RQ
        rw [hx]
        exact y.property
      · apply Subtype.ext
        exact hx
    letI : LieAlgebra.IsSolvable f.ker :=
      LieAlgebra.le_solvable_ideal_solvable hker inferInstance
    let kerIncl : g.ker →ₗ⁅K⁆ f.ker :=
      { toFun := fun x ↦ ⟨x.1.1, by
          rw [LieHom.mem_ker]
          exact congrArg Subtype.val (LieHom.mem_ker.mp x.property)⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl
        map_lie' := by intros; rfl }
    have hkerIncl : Function.Injective kerIncl := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : f.ker ↦ (z : L)) hxy
    letI : LieAlgebra.IsSolvable g.ker :=
      hkerIncl.lieAlgebra_isSolvable
    letI : LieAlgebra.IsSolvable P :=
      isSolvable_of_surjective_of_solvable_ker g hg
    have hPle : P ≤ R :=
      (LieAlgebra.LieIdeal.solvable_iff_le_radical K L P).mp inferInstance
    intro y hy
    obtain ⟨x, hxy⟩ := hf y
    have hxP : x ∈ P := by
      change f x ∈ RQ
      rw [hxy]
      exact hy
    have hxR : x ∈ R := hPle hxP
    rw [← hxy]
    exact LieIdeal.mem_map hxR

@[simp]
theorem quotientLieHom_ker (I : LieIdeal K L) :
    (Submission.RadicalFlag.quotientLieHom I).ker = I := by
  ext x
  rw [LieHom.mem_ker]
  change LieSubmodule.Quotient.mk x = 0 ↔ x ∈ I
  exact LieSubmodule.Quotient.mk_eq_zero (N := I)

/-- The radical of a quotient by an ideal in the radical is the image of the radical. -/
theorem radical_quotient_eq [FiniteDimensional K L]
    (I : LieIdeal K L) (hI : I ≤ LieAlgebra.radical K L) :
    LieAlgebra.radical K (L ⧸ I) =
      (LieAlgebra.radical K L).map (Submission.RadicalFlag.quotientLieHom I) := by
  symm
  apply radical_map_eq_of_surjective
    (Submission.RadicalFlag.quotientLieHom I)
    (Submission.RadicalFlag.quotientLieHom_surjective I)
  rw [quotientLieHom_ker]
  exact hI

/-- Trivial radical is preserved by Lie equivalence. -/
theorem radical_eq_bot_of_equiv {Q : Type u} [LieRing Q] [LieAlgebra K Q]
    [FiniteDimensional K L] [FiniteDimensional K Q]
    (e : L ≃ₗ⁅K⁆ Q) (hQ : LieAlgebra.radical K Q = ⊥) :
    LieAlgebra.radical K L = ⊥ := by
  have hmap := radical_map_eq_of_surjective
    (e : L →ₗ⁅K⁆ Q) e.surjective (by
      have hker : (e : L →ₗ⁅K⁆ Q).ker = ⊥ :=
        (LieHom.ker_eq_bot (e : L →ₗ⁅K⁆ Q)).mpr e.injective
      rw [hker]
      exact bot_le)
  rw [hQ] at hmap
  exact LieIdeal.bot_of_map_eq_bot e.injective hmap
theorem exists_lieSection_of_isExtension {S A T : Type u} [LieRing S] [LieAlgebra K S]
    [LieRing A] [LieAlgebra K A] [LieRing T] [LieAlgebra K T]
    [IsLieAbelian A] [CharZero K] [FiniteDimensional K S]
    [FiniteDimensional K A] [LieAlgebra.HasTrivialRadical K S]
    (i : A →ₗ⁅K⁆ T) (p : T →ₗ⁅K⁆ S)
    (hExt : LieAlgebra.IsExtension i p) (hker : IsAtom p.ker) :
    ∃ s : S →ₗ⁅K⁆ T, Function.LeftInverse p s := by
  let E := hExt.extension
  have hEker : IsAtom E.proj.ker := hker
  obtain ⟨s, hs⟩ :=
    Submission.Whitehead.LieAlgebra.Extension.exists_lieSection_of_isAtom E hEker
  exact ⟨s, hs⟩

theorem exists_radical_complement_with_semisimple [CharZero K] [FiniteDimensional K L] :
    ∃ H : LieSubalgebra K L,
      IsCompl (LieAlgebra.radical K L).toSubmodule H.toSubmodule ∧
        LieAlgebra.radical K H = ⊥ := by
  classical
  let motive : ℕ → Prop := fun n ↦
    ∀ (T : Type u) [LieRing T] [LieAlgebra K T] [FiniteDimensional K T],
      Module.finrank K T = n →
        ∃ H : LieSubalgebra K T,
          IsCompl (LieAlgebra.radical K T).toSubmodule H.toSubmodule ∧
            LieAlgebra.radical K H = ⊥
  have hall : ∀ n, motive n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T instTRing instTAlg instTFinite hdim
      let R := LieAlgebra.radical K T
      by_cases hR : R = ⊥
      · refine ⟨⊤, ?_, ?_⟩
        · simpa [R, hR] using
            (isCompl_bot_top : IsCompl (⊥ : Submodule K T) ⊤)
        · exact radical_eq_bot_of_equiv LieSubalgebra.topEquiv hR
      · let D := LieAlgebra.derivedAbelianOfIdeal R
        have hDne : D ≠ ⊥ := by
          intro hD
          apply hR
          exact (LieAlgebra.abelian_of_solvable_ideal_eq_bot_iff R).mp hD
        have hDle : D ≤ R := by
          dsimp [D, LieAlgebra.derivedAbelianOfIdeal]
          split
          · exact bot_le
          · exact LieAlgebra.derivedSeriesOfIdeal_le_self _ _
        obtain ⟨A, hAatom, hAleD⟩ :=
          (eq_bot_or_exists_atom_le D).resolve_left hDne
        have hAleR : A ≤ R := hAleD.trans hDle
        letI : IsLieAbelian D := LieAlgebra.abelian_derivedAbelianOfIdeal R
        letI : IsLieAbelian A :=
          (LieIdeal.inclusion_injective hAleD).isLieAbelian inferInstance
        letI : Nontrivial A :=
          (LieSubmodule.nontrivial_iff_ne_bot K T T).mpr hAatom.ne_bot
        have hQlt : Module.finrank K (T ⧸ A) < Module.finrank K T := by
          calc
            Module.finrank K (T ⧸ A) <
                Module.finrank K (T ⧸ A) + Module.finrank K A :=
              Nat.lt_add_of_pos_right (Module.finrank_pos (R := K) (M := A))
            _ = Module.finrank K T := A.toSubmodule.finrank_quotient_add_finrank
        obtain ⟨Hbar, hHbarCompl, hHbarRad⟩ :=
          ih (Module.finrank K (T ⧸ A)) (by rwa [← hdim]) (T ⧸ A) rfl
        let q := Submission.RadicalFlag.quotientLieHom A
        have hRQ : LieAlgebra.radical K (T ⧸ A) = R.map q := by
          exact radical_quotient_eq A hAleR
        let P : LieSubalgebra K T := Hbar.comap q
        let fP : P →ₗ⁅K⁆ Hbar :=
          { toFun := fun x ↦ ⟨q x, x.property⟩
            map_add' := by intros; ext; simp
            map_smul' := by intros; ext; simp
            map_lie' := by intros; ext; simp }
        have hfP : Function.Surjective fP := by
          intro y
          obtain ⟨x, hx⟩ := Submission.RadicalFlag.quotientLieHom_surjective A (y : T ⧸ A)
          refine ⟨⟨x, ?_⟩, ?_⟩
          · change q x ∈ Hbar
            rw [hx]
            exact y.property
          · apply Subtype.ext
            exact hx
        let kerToA : fP.ker →ₗ⁅K⁆ A :=
          { toFun := fun x ↦ ⟨x.1.1, by
              apply (LieSubmodule.Quotient.mk_eq_zero (N := A)).mp
              exact congrArg Subtype.val (LieHom.mem_ker.mp x.property)⟩
            map_add' := by intros; rfl
            map_smul' := by intros; rfl
            map_lie' := by intros; rfl }
        have hkerToA : Function.Injective kerToA := by
          intro x y hxy
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : A ↦ (z : T)) hxy
        letI : IsLieAbelian fP.ker :=
          hkerToA.isLieAbelian inferInstance
        have hkerle : fP.ker ≤ LieAlgebra.radical K P :=
          (LieAlgebra.LieIdeal.solvable_iff_le_radical K P fP.ker).mp inferInstance
        have hmap := radical_map_eq_of_surjective fP hfP hkerle
        rw [hHbarRad] at hmap
        have hRadP : LieAlgebra.radical K P = fP.ker := by
          apply le_antisymm
          · exact LieIdeal.map_eq_bot_iff.mp hmap
          · exact hkerle
        have hRcapP {x : T} (hxR : x ∈ R) (hxP : x ∈ P) : x ∈ A := by
          have hqxR : q x ∈ LieAlgebra.radical K (T ⧸ A) := by
            rw [hRQ]
            exact LieIdeal.mem_map hxR
          have hqxH : q x ∈ Hbar := hxP
          have hqxInf : q x ∈
              (LieAlgebra.radical K (T ⧸ A)).toSubmodule ⊓ Hbar.toSubmodule :=
            ⟨hqxR, hqxH⟩
          have hqxBot : q x ∈ (⊥ : Submodule K (T ⧸ A)) := by
            rw [← hHbarCompl.inf_eq_bot]
            exact hqxInf
          have hqxzero : q x = 0 := by simpa using hqxBot
          change LieSubmodule.Quotient.mk' A x = 0 at hqxzero
          exact (LieSubmodule.Quotient.mk_eq_zero (N := A)).mp hqxzero
        have hRPtop : R.toSubmodule ⊔ P.toSubmodule = ⊤ := by
          apply top_unique
          intro x _
          have hqxTop : q x ∈ (⊤ : Submodule K (T ⧸ A)) := Submodule.mem_top
          rw [← hHbarCompl.sup_eq_top] at hqxTop
          obtain ⟨yr, hyr, yh, hyh, hyadd⟩ := Submodule.mem_sup.mp hqxTop
          rw [hRQ] at hyr
          obtain ⟨r, hr⟩ := LieIdeal.mem_map_of_surjective
            (Submission.RadicalFlag.quotientLieHom_surjective A) hyr
          obtain ⟨p, hp⟩ := Submission.RadicalFlag.quotientLieHom_surjective A yh
          have hpP : p ∈ P := by
            change q p ∈ Hbar
            rw [hp]
            exact hyh
          let a := x - (r : T) - p
          have ha : a ∈ A := by
            have hqa : q a = 0 := by
              dsimp [a]
              rw [map_sub, map_sub, hr, hp, ← hyadd]
              abel
            change LieSubmodule.Quotient.mk' A a = 0 at hqa
            exact (LieSubmodule.Quotient.mk_eq_zero (N := A)).mp hqa
          refine Submodule.mem_sup.mpr ⟨(r : T) + a, R.add_mem r.property (hAleR ha), p, hpP, ?_⟩
          dsimp [a]
          abel
        by_cases hPtop : P = ⊤
        · have hRleA : R ≤ A := by
            intro x hx
            apply hRcapP hx
            rw [hPtop]
            exact LieSubalgebra.mem_top x
          have hRA : R = A := le_antisymm hRleA hAleR
          have hQrad : LieAlgebra.radical K (T ⧸ A) = ⊥ := by
            rw [radical_quotient_eq A hAleR]
            change R.map q = ⊥
            rw [hRA]
            apply LieIdeal.map_eq_bot_iff.mpr
            rw [quotientLieHom_ker]
          letI : LieAlgebra.HasTrivialRadical K (T ⧸ A) := ⟨hQrad⟩
          have hExt : LieAlgebra.IsExtension A.incl q := by
            refine
              { ker_eq_bot := LieIdeal.ker_incl A
                range_eq_top := (LieHom.range_eq_top q).mpr
                  (Submission.RadicalFlag.quotientLieHom_surjective A)
                exact := ?_ }
            rw [quotientLieHom_ker]
            exact A.incl_range
          have hqker : IsAtom q.ker := by
            rw [quotientLieHom_ker]
            exact hAatom
          obtain ⟨s, hs⟩ := exists_lieSection_of_isExtension A.incl q hExt hqker
          let H : LieSubalgebra K T := s.range
          have hcompl : IsCompl R.toSubmodule H.toSubmodule := by
            rw [hRA]
            refine ⟨?_, ?_⟩
            · rw [disjoint_iff]
              apply le_antisymm
              · intro x hx
                rcases hx with ⟨hxA, hxH⟩
                change x ∈ s.range at hxH
                rw [LieHom.mem_range] at hxH
                obtain ⟨y, rfl⟩ := hxH
                have hqzero : q (s y) = 0 := by
                  change LieSubmodule.Quotient.mk' A (s y) = 0
                  exact (LieSubmodule.Quotient.mk_eq_zero (N := A)).mpr hxA
                have hyzero : y = 0 := by
                  rw [hs y] at hqzero
                  exact hqzero
                rw [hyzero, map_zero]
                exact Submodule.zero_mem _
              · exact bot_le
            · rw [codisjoint_iff]
              apply top_unique
              intro x _
              let a := x - s (q x)
              have ha : a ∈ A := by
                apply (LieSubmodule.Quotient.mk_eq_zero (N := A)).mp
                change q a = 0
                dsimp [a]
                rw [map_sub]
                rw [hs (q x)]
                exact sub_self _
              have hsx : s (q x) ∈ H := by
                change s (q x) ∈ s.range
                exact LieHom.mem_range_self s (q x)
              exact Submodule.mem_sup.mpr ⟨a, ha, s (q x), hsx, by dsimp [a]; abel⟩
          let e : (T ⧸ A) ≃ₗ⁅K⁆ H := s.equivRangeOfInjective hs.injective
          have hHrad : LieAlgebra.radical K H = ⊥ :=
            radical_eq_bot_of_equiv e.symm hQrad
          exact ⟨H, hcompl, hHrad⟩
        · have hPsub : P.toSubmodule ≠ ⊤ := by
            intro hsub
            apply hPtop
            apply LieSubalgebra.toSubmodule_injective
            simpa using hsub
          have hPlt : Module.finrank K P < Module.finrank K T :=
            Submodule.finrank_lt hPsub
          obtain ⟨HP, hHPcompl, hHPrad⟩ :=
            ih (Module.finrank K P) (by rwa [← hdim]) P rfl
          let H : LieSubalgebra K T := HP.map P.incl
          have hRadPtoA {p : P} (hp : p ∈ LieAlgebra.radical K P) : (p : T) ∈ A := by
            have hpker : p ∈ fP.ker := by
              rw [← hRadP]
              exact hp
            have hzero := LieHom.mem_ker.mp hpker
            have hqzero : q (p : T) = 0 := congrArg Subtype.val hzero
            change LieSubmodule.Quotient.mk' A (p : T) = 0 at hqzero
            exact (LieSubmodule.Quotient.mk_eq_zero (N := A)).mp hqzero
          have hAtoRadP {p : P} (hp : (p : T) ∈ A) :
              p ∈ LieAlgebra.radical K P := by
            rw [hRadP, LieHom.mem_ker]
            apply Subtype.ext
            change q (p : T) = 0
            change LieSubmodule.Quotient.mk' A (p : T) = 0
            exact (LieSubmodule.Quotient.mk_eq_zero (N := A)).mpr hp
          have hcompl : IsCompl R.toSubmodule H.toSubmodule := by
            refine ⟨?_, ?_⟩
            · rw [disjoint_iff]
              apply le_antisymm
              · intro x hx
                rcases hx with ⟨hxR, hxH⟩
                change x ∈ HP.map P.incl at hxH
                rw [LieSubalgebra.mem_map] at hxH
                obtain ⟨p, hpHP, hpx⟩ := hxH
                have hxP : x ∈ P := by
                  rw [← hpx]
                  exact p.property
                have hxA : x ∈ A := hRcapP hxR hxP
                have hpA : (p : T) ∈ A := by
                  change P.incl p ∈ A
                  rw [hpx]
                  exact hxA
                have hpRad : p ∈ LieAlgebra.radical K P := hAtoRadP hpA
                have hpInf : p ∈ (LieAlgebra.radical K P).toSubmodule ⊓ HP.toSubmodule :=
                  ⟨hpRad, hpHP⟩
                have hpBot : p ∈ (⊥ : Submodule K P) := by
                  rw [← hHPcompl.inf_eq_bot]
                  exact hpInf
                have hpzero : p = 0 := (Submodule.mem_bot K).mp hpBot
                have hxzero : x = 0 := by
                  rw [← hpx, hpzero, map_zero]
                exact (Submodule.mem_bot K).mpr hxzero
              · exact bot_le
            · rw [codisjoint_iff]
              apply top_unique
              intro x _
              have hxRP : x ∈ R.toSubmodule ⊔ P.toSubmodule := by
                rw [hRPtop]
                exact Submodule.mem_top
              obtain ⟨r, hr, p, hp, hrp⟩ := Submodule.mem_sup.mp hxRP
              let pP : P := ⟨p, hp⟩
              have hpTop : pP ∈ (⊤ : Submodule K P) := Submodule.mem_top
              rw [← hHPcompl.sup_eq_top] at hpTop
              obtain ⟨rp, hrpRad, h, hh, hrph⟩ := Submodule.mem_sup.mp hpTop
              have hrpR : (rp : T) ∈ R := hAleR (hRadPtoA hrpRad)
              have hhH : (h : T) ∈ H := by
                change (h : T) ∈ HP.map P.incl
                rw [LieSubalgebra.mem_map]
                exact ⟨h, hh, rfl⟩
              refine Submodule.mem_sup.mpr
                ⟨r + (rp : T), R.add_mem hr hrpR, (h : T), hhH, ?_⟩
              have hrphT : (rp : T) + (h : T) = p :=
                congrArg Subtype.val hrph
              rw [← hrp, ← hrphT]
              abel
          let fH : HP →ₗ⁅K⁆ H :=
            { toFun := fun x ↦ ⟨((x : P) : T), by
                change ((x : P) : T) ∈ HP.map P.incl
                rw [LieSubalgebra.mem_map]
                exact ⟨x, x.property, rfl⟩⟩
              map_add' := by intros; ext; rfl
              map_smul' := by intros; ext; rfl
              map_lie' := by intros; ext; rfl }
          have hfHinj : Function.Injective fH := by
            intro x y hxy
            apply Subtype.ext
            apply Subtype.ext
            exact congrArg (fun z : H ↦ (z : T)) hxy
          have hfHsurj : Function.Surjective fH := by
            intro y
            have hy : (y : T) ∈ HP.map P.incl := y.property
            rw [LieSubalgebra.mem_map] at hy
            obtain ⟨p, hp, hpy⟩ := hy
            refine ⟨⟨p, hp⟩, ?_⟩
            apply Subtype.ext
            exact hpy
          let eH : HP ≃ₗ⁅K⁆ H := LieEquiv.ofBijective fH ⟨hfHinj, hfHsurj⟩
          have hHrad : LieAlgebra.radical K H = ⊥ :=
            radical_eq_bot_of_equiv eH.symm hHPrad
          exact ⟨H, hcompl, hHrad⟩
  exact hall (Module.finrank K L) L rfl

/-- A finite-dimensional characteristic-zero Lie algebra has a Lie subalgebra complementary to
its solvable radical. -/
theorem exists_radical_complement [CharZero K] [FiniteDimensional K L] :
    ∃ H : LieSubalgebra K L,
      IsCompl (LieAlgebra.radical K L).toSubmodule H.toSubmodule := by
  obtain ⟨H, hcompl, _⟩ := exists_radical_complement_with_semisimple (K := K) (L := L)
  exact ⟨H, hcompl⟩

/-- The adjoint action of a subalgebra on an ambient ideal. -/
def idealAction (I : LieIdeal K L) (H : LieSubalgebra K L) :
    H →ₗ⁅K⁆ LieDerivation K I I where
  toLinearMap :=
    { toFun := fun h ↦ Submission.RadicalFlag.idealAdDerivation I (h : L)
      map_add' := by
        intro x y
        ext z
        simp [Submission.RadicalFlag.idealAdDerivation_apply]
      map_smul' := by
        intro c x
        ext z
        simp [Submission.RadicalFlag.idealAdDerivation_apply] }
  map_lie' := by
    intro x y
    apply LieDerivation.ext
    intro z
    apply Subtype.ext
    simp only [LieDerivation.lie_apply,
      Submission.RadicalFlag.idealAdDerivation_apply]
    rw [LieSubalgebra.coe_bracket, Submodule.coe_sub]
    repeat rw [Submission.RadicalFlag.idealAdDerivation_apply]
    rw [leibniz_lie]
    abel

@[simp]
theorem idealAction_apply (I : LieIdeal K L) (H : LieSubalgebra K L)
    (h : H) (x : I) :
    ((idealAction I H h x : I) : L) = ⁅(h : L), (x : L)⁆ :=
  rfl

/-- Complementary internal ideal/subalgebra data gives the external semidirect presentation used by
the quotient-extension construction. -/
noncomputable def complementSemidirectEquiv (I : LieIdeal K L) (H : LieSubalgebra K L)
    (hcompl : IsCompl I.toSubmodule H.toSubmodule) :
    (I ⋊⁅idealAction I H⁆ H) ≃ₗ⁅K⁆ L := by
  let eLin : (I ⋊⁅idealAction I H⁆ H) ≃ₗ[K] L :=
    (LieAlgebra.SemiDirectSum.toProdl (idealAction I H)).trans
      (I.toSubmodule.prodEquivOfIsCompl H.toSubmodule hcompl)
  exact
    { __ := eLin
      map_lie' := by
        intro x y
        change
          ((⁅x.left, y.left⁆ + idealAction I H x.right y.left -
              idealAction I H y.right x.left : I) : L) +
              (⁅x.right, y.right⁆ : H) =
            ⁅(x.left : L) + (x.right : L), (y.left : L) + (y.right : L)⁆
        change ⁅(x.left : L), (y.left : L)⁆ +
              ⁅(x.right : L), (y.left : L)⁆ -
              ⁅(y.right : L), (x.left : L)⁆ + ⁅(x.right : L), (y.right : L)⁆ = _
        simp only [lie_add, add_lie]
        have hskew : ⁅(x.left : L), (y.right : L)⁆ =
            -⁅(y.right : L), (x.left : L)⁆ :=
          (lie_skew (x.left : L) (y.right : L)).symm
        rw [hskew]
        abel }

@[simp]
theorem complementSemidirectEquiv_inl (I : LieIdeal K L) (H : LieSubalgebra K L)
    (hcompl : IsCompl I.toSubmodule H.toSubmodule) (x : I) :
    complementSemidirectEquiv I H hcompl
        (LieAlgebra.SemiDirectSum.inl (idealAction I H) x) = (x : L) := by
  change (x : L) + (0 : H) = (x : L)
  simp

/-- Once a Levi-style external semidirect presentation is available, the derivation-stable
refinement of the radical representation extends it to the ambient algebra without losing
separation of the original center. -/
theorem exists_centerSeparatedRepresentation_of_split
    [CharZero K] [FiniteDimensional K L]
    (ψ : H →ₗ⁅K⁆ LieDerivation K (LieAlgebra.radical K L) (LieAlgebra.radical K L))
    (e : (LieAlgebra.radical K L ⋊⁅ψ⁆ H) ≃ₗ⁅K⁆ L)
    (hinl : ∀ r : LieAlgebra.radical K L,
      e (LieAlgebra.SemiDirectSum.inl ψ r) = (r : L)) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
      (_ : FiniteDimensional K W) (τ : L →ₗ⁅K⁆ Module.End K W),
      ∀ z : L, z ∈ LieAlgebra.center K L → τ z = 0 → z = 0 := by
  classical
  obtain ⟨V, instVAdd, instVModule, instVFinite, σ, hσcenter, hσnil⟩ :=
    Submission.RadicalFlag.exists_radicalRepresentation (K := K) (L := L)
  letI : AddCommGroup V := instVAdd
  letI : Module K V := instVModule
  letI : FiniteDimensional K V := instVFinite
  let data := Classical.choice
    (Submission.CofiniteExtension.exists_stableNilradicalRefinement σ hσnil)
  letI : FiniteDimensional K
      (UniversalEnvelopingAlgebra K (LieAlgebra.radical K L) ⧸ data.ideal) :=
    data.quotientFiniteDimensional
  let τSD := data.toStableQuotient.semiDirectRepresentation ψ
  let τ : L →ₗ⁅K⁆ Module.End K
      (UniversalEnvelopingAlgebra K (LieAlgebra.radical K L) ⧸ data.ideal) :=
    τSD.comp e.symm
  refine ⟨UniversalEnvelopingAlgebra K (LieAlgebra.radical K L) ⧸ data.ideal,
    inferInstance, inferInstance, inferInstance, τ, ?_⟩
  intro z hzCenter hτz
  let zCenter : LieAlgebra.center K L := ⟨z, hzCenter⟩
  let zRadical := Submission.RadicalFlag.centerToRadical zCenter
  have hzCenterZero : zCenter = 0 := by
    apply hσcenter zCenter
    apply data.toStableQuotient.semiDirectRepresentation_inl_kernel_le ψ
    rw [LinearMap.mem_ker]
    have heq : e.symm z = LieAlgebra.SemiDirectSum.inl ψ zRadical := by
      apply e.injective
      change e (e.symm z) = e (LieAlgebra.SemiDirectSum.inl ψ zRadical)
      rw [e.apply_symm_apply, hinl]
      rfl
    change τSD (e.symm z) = 0 at hτz
    rw [heq] at hτz
    exact hτz
  exact congrArg (fun w : LieAlgebra.center K L ↦ (w : L)) hzCenterZero

/-- An internal complement to the radical supplies the center-separating ambient representation. -/
theorem exists_centerSeparatedRepresentation_of_complement
    [CharZero K] [FiniteDimensional K L]
    (H : LieSubalgebra K L)
    (hcompl : IsCompl (LieAlgebra.radical K L).toSubmodule H.toSubmodule) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
      (_ : FiniteDimensional K W) (τ : L →ₗ⁅K⁆ Module.End K W),
      ∀ z : L, z ∈ LieAlgebra.center K L → τ z = 0 → z = 0 := by
  exact exists_centerSeparatedRepresentation_of_split
    (idealAction (LieAlgebra.radical K L) H)
    (complementSemidirectEquiv (LieAlgebra.radical K L) H hcompl)
    (complementSemidirectEquiv_inl (LieAlgebra.radical K L) H hcompl)

/-- After a radical complement is chosen, adjoining the adjoint module produces a faithful
finite-dimensional representation of the ambient algebra. -/
theorem exists_faithfulRepresentation_of_complement
    [CharZero K] [FiniteDimensional K L]
    (H : LieSubalgebra K L)
    (hcompl : IsCompl (LieAlgebra.radical K L).toSubmodule H.toSubmodule) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (_ : FiniteDimensional K V) (ρ : L →ₗ⁅K⁆ Module.End K V),
      Function.Injective ρ := by
  obtain ⟨W, instWAdd, instWModule, instWFinite, τ, hτ⟩ :=
    exists_centerSeparatedRepresentation_of_complement H hcompl
  letI : AddCommGroup W := instWAdd
  letI : Module K W := instWModule
  letI : FiniteDimensional K W := instWFinite
  refine ⟨W × L, inferInstance, inferInstance, inferInstance,
    Submission.Helpers.adjoinAdjoint τ, ?_⟩
  exact Submission.Helpers.adjoinAdjoint_injective τ hτ

end Submission.LeviExtension
