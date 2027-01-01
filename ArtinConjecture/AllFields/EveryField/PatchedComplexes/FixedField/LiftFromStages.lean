import ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.ChoiceOfPrimes
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.FixedFieldPlaces
open _root_.ArtinAllFields.Cx Function Filter
open ArtinSoluble hiding eps
open IsLocalRing
variable {p N : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {G A : Type} [CommGroup G] [CommRing A] [IsLocalRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)]

theorem exists_zpow {g : G} {k : ℕ} (h : g ^ p ^ k = 1) : ∃ f : Multiplicative ℤ_[p] →* G, f (.ofAdd 1) = g := by
  obtain ⟨f, e⟩ : ∃ f : ZMod (p ^ k) →+ Additive G, f (1 : ℤ) = .ofMul g :=
    ⟨ZMod.lift _ ⟨zmultiplesHom _ (.ofMul g), (zpow_natCast g _).trans h⟩, (ZMod.lift_coe ..).trans (one_zsmul _)⟩
  rw [Int.cast_one] at e
  exact ⟨AddMonoidHom.toMultiplicativeLeft (f.comp (PadicInt.toZModPow k).toAddMonoidHom), by simp [e]⟩

theorem exists_group (st : ∀ j, IsSt p (R j)) : ∃ (G : Type) (_ : CommGroup G) (ι : G →* StageRingProduct R), (∀ a, (∃ g, ι g = a) ↔ ∀ i, IsNilpotent (a i - 1)) ∧
    ∀ g, ∃ f : Multiplicative ℤ_[p] →* G, f (.ofAdd 1) = g := by
  choose k o using fun j => exists_exponent (st j)
  refine ⟨∀ i : StageIndex₂, rootsOfUnity (p ^ k i.1) (R i.1), inferInstance, ⟨⟨fun g i => (g i).1.1, rfl⟩, fun _ _ => rfl⟩,
    fun a => ⟨?_, fun h => ⟨fun i => rootsOfUnity.mkOfPowEq _ (o _ _ (h i)), rfl⟩⟩, fun g => ?_⟩
  · rintro ⟨g, rfl⟩ i; exact nil_of_pow (st _) ((mem_rootsOfUnity' _ _).1 (g i).2)
  choose f e using fun i => exists_zpow (p := p) (g := g i) (k := k i.1) (Subtype.ext (g i).2)
  exact ⟨MonoidHom.pi f, funext e⟩

omit hp in
theorem mem_max {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x) (st : ∀ j, IsSt p (R j)) (b : A) : b ∈ maximalIdeal A ↔ ∃ a : StageRingProduct R, (∀ i, IsNilpotent (a i)) ∧ x a = b := by
  obtain ⟨r, g, -, ker⟩ := l.ker
  have c {a b : StageRingProduct R} (h : ∀ᶠ i in StageUltrafilter₃, a i = b i) : x a = x b := by
    rw [← sub_eq_zero, ← x.map_sub, ker]; exact fun n => h.mono fun i e => by simp [e]
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := l.surj b
    refine ⟨fun i => if IsUnit (a i) then 0 else a i, fun i => ?_, c ((Ultrafilter.eventually_not.2 fun u => ?_).mono fun i (h : ¬ IsUnit (a i)) => if_neg h)⟩
    · dsimp only; split_ifs with u; exacts [.zero, (nil_iff (st _) _).2 u]
    exact h (.of_mul_eq_one (x fun i => Ring.inverse (a i)) (by rw [← x.map_mul, ← x.map_one]; exact c (u.mono fun i => Ring.mul_inverse_cancel _)))
  · rintro ⟨a, h, rfl⟩ u
    obtain ⟨b, e⟩ := l.surj.exists.1 u.exists_right_inv
    have : IsUnit (1 - a * b) := Pi.isUnit_iff.2 fun i => IsNilpotent.isUnit_one_sub ((nilradical _).mul_mem_right (b i) (h i))
    simpa [e] using this.map x

variable [IsNoetherianRing A]

theorem padicInt_monoidHom_ext (m : (p : A) ∈ maximalIdeal A) {f f' : Multiplicative ℤ_[p] →* A} (h : ∀ a, f a - 1 ∈ maximalIdeal A) (h' : ∀ a, f' a - 1 ∈ maximalIdeal A)
    (e : f (.ofAdd 1) = f' (.ofAdd 1)) (a) : f a = f' a := (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).2 fun n => by
  obtain ⟨k, c, rfl⟩ : ∃ (k : ℕ) (c : Multiplicative ℤ_[p]), a = .ofAdd 1 ^ k * c ^ p ^ n := by
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (a.toAdd.appr_spec n)
    exact ⟨a.toAdd.appr n, .ofAdd c, Multiplicative.toAdd.injective (by simp [← e])⟩
  simp only [map_mul, map_pow, e, smul_eq_mul, Ideal.mul_top]
  exact .mul .rfl ((SModEq.pow_pow_add_one m ((SModEq.sub_mem.2 (h c)).trans (SModEq.sub_mem.2 (h' c)).symm) n).mono (Ideal.pow_le_pow_right n.le_succ))

theorem ok_of_small_of_isDeep {y : Datum N A S} (h : y.Small) (dp : S.IsDeep) (m : ¬ IsUnit (p : A)) : y.st.Ok := by
  have nil (j) {a : A} (h : ¬ IsUnit a) : IsNilpotent (Ideal.Quotient.mk (maximalIdeal A ^ (j + 1)) a) :=
    ⟨j + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow h _⟩
  have st (j) : IsSt p (A ⧸ maximalIdeal A ^ (j + 1)) := by
    have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (Ideal.pow_le_self (Nat.add_one_ne_zero j)))
    have k : ∀ x : A ⧸ maximalIdeal A ^ (j + 1), IsNilpotent x ↔ ¬ IsUnit x :=
      Ideal.Quotient.mk_surjective.forall.2 fun a => ⟨IsNilpotent.not_isUnit, fun n => nil j fun u => n (u.map _)⟩
    obtain ⟨_, l⟩ := ((Ring.krullDimLE_zero_and_isLocalRing_tfae (A ⧸ maximalIdeal A ^ (j + 1))).out 1 3).2 k
    exact ⟨l, IsNoetherianRing.isArtinianRing_of_krullDimLE_zero, nil j m⟩
  exact ⟨dp, st, fun j => ⟨fun i a => (nil_iff (st j.1) _).1 (nil _ (h.δ i a)), fun v i => (nil_iff (st j.1) _).1 (nil _ (h.η v i))⟩⟩

end ArtinAllFields.EF.Sh.FixedFieldPlaces
