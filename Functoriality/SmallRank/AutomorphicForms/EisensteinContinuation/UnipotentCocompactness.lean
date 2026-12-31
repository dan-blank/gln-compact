import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.DoubleCosets
import Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Functoriality.SmallRank.LFunctions.Unfolding.FourierExpansion
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.WhittakerContinuity
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.L
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem UnipotentRadical.mono' {A ι : Type} [CommRing A] [DecidableEq ι] {wt wt' : ι → ℤ} {g : Matrix ι ι A} (h : Rad wt g)
    (hw : ∀ a b, wt' a ≤ wt' b → wt a ≤ wt b) : Rad wt' g := fun a b e => h a b (hw a b e)
theorem adelicRadical_mono {wt wt' : Fin n ⊕ Fin n → ℤ} (hw : ∀ a b, wt' a ≤ wt' b → wt a ≤ wt b) :
    adelicUnipotentRadicalSp (F := F) S0 wt ≤ adelicUnipotentRadicalSp S0 wt' := fun _ h =>
  let ⟨a, b, c⟩ := mem_adelicRadicalSp_iff.1 h
  mem_adelicRadicalSp_iff.2 ⟨fun w => UnipotentRadical.mono' (a w) hw, fun w => UnipotentRadical.mono' (b w) hw, UnipotentRadical.mono' c hw⟩
theorem adelicRadicalGL_mono {wt wt' : Fin n → ℤ} (hw : ∀ a b, wt' a ≤ wt' b → wt a ≤ wt b) :
    adelicUnipotentRadicalGL F S0 (Fin n) wt ≤ adelicUnipotentRadicalGL F S0 (Fin n) wt' := fun _ h =>
  mem_adelicRadicalGL_iff.2 ⟨UnipotentRadical.mono' (mem_adelicRadicalGL_iff.1 h).1 hw, UnipotentRadical.mono' (mem_adelicRadicalGL_iff.1 h).2 hw⟩
theorem RR_ext_evR_evS {x y : RR F S0} (h : ∀ w, evR w x = evR w y) (h' : ∀ v, evS v x = evS v y) : x = y :=
  Prod.ext (funext h) (funext h')
theorem levi_mem_adelicRadical_iff {l : Fin n → ℤ} {a : AdelicGL F S0 (Fin n)} : mA a ∈ adelicUnipotentRadicalSp S0 (wl l) ↔ a ∈ adelicUnipotentRadicalGL F S0 (Fin n) l := by
  rw [mem_adelicRadicalSp_iff_unipotentRadicalSp, mem_adelicRadicalGL_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun i j e => RR_ext_evR_evS (fun w => ?_) fun w => ?_, mS_mem_unipotentRadicalSp_iff_rad.1 h3⟩,
    fun ⟨h1, h2⟩ => ⟨fun w => mS_mem_unipotentRadicalSp_iff_rad.2 (h1.map _), fun w => mS_mem_unipotentRadicalSp_iff_rad.2 (h1.map _), mS_mem_unipotentRadicalSp_iff_rad.2 h2⟩⟩
  · refine (mS_mem_unipotentRadicalSp_iff_rad.1 (h1 w) i j e).trans ?_
    simp [one_apply, apply_ite (evR w)]
  · refine (mS_mem_unipotentRadicalSp_iff_rad.1 (h2 w) i j e).trans ?_
    simp [one_apply, apply_ite (evS w)]
def m0 (c : Fin n) : Fin n → ℤ := fun a => if a ≤ c then 1 else 0
def m1 (c : Fin n) : Fin n → ℤ := fun a => m0 c a + 1
theorem m0_bd (c a : Fin n) : 0 ≤ m0 c a ∧ m0 c a ≤ 1 := by unfold m0; split_ifs <;> simp
theorem U_le (c : Fin n) : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) ≤ adelicUnipotentRadicalSp S0 (wl (m1 c)) := adelicRadical_mono (by
  rintro (a | a) (b | b) h <;> simp [maximalParabolicWeight, wl, m1] at h ⊢
  have := m0_bd c a; have := m0_bd c b; omega)
theorem dec {c : Fin n} {v : GA F S0 n} (h : v ∈ adelicUnipotentRadicalSp S0 (wl (m1 c))) :
    ∃ r ∈ adelicUnipotentRadicalGL F S0 (Fin n) (m0 c), ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), v = mA r * u := by
  obtain ⟨a, -, u, hu, rfl⟩ := E6.exists_borelRadical_decomposition (adelicRadical_mono (wt' := wtB n) (by
    rintro (a | a) (b | b) h <;> have := a.2 <;> have := b.2 <;>
      simp only [wtB, wl, m1, m0, Sum.elim_inl, Sum.elim_inr, Fin.le_def] at h ⊢ <;> split_ifs <;> omega) h)
  exact ⟨a, adelicRadicalGL_mono (fun a b h => by simpa [m1] using h)
    (levi_mem_adelicRadical_iff.1 ((Subgroup.mul_mem_cancel_right _ (U_le c hu)).1 h)), u, hu, rfl⟩
theorem rad_comm {A : Type} [CommRing A] {c : Fin n} {x y : Matrix (Fin n) (Fin n) A} (hx : Rad (m0 c) x)
    (hy : Rad (m0 c) y) : x * y = y * x := by
  have k : ∀ {x y : Matrix (Fin n) (Fin n) A}, Rad (m0 c) x → Rad (m0 c) y → (x - 1) * (y - 1) = 0 := by
    intro x y hx hy
    ext a b
    rw [mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := m0_bd c a; have := m0_bd c b; have := m0_bd c k
    by_cases h : m0 c a ≤ m0 c k
    · simp [hx a k h]
    · simp [hy k b (by omega)]
  have h1 := k hx hy
  have h2 := k hy hx
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, sub_sub, sub_eq_zero] at h1 h2
  rw [h1, h2]; abel
def Cut (l : Fin n → ℤ) (c : Fin n) : Prop := (∃ b, c < b) ∧ ∀ x y, x ≤ c → c < y → l y < l x
theorem Cut.le {l : Fin n → ℤ} {c} (h : Cut l c) : adelicUnipotentRadicalGL F S0 (Fin n) (m0 c) ≤ adelicUnipotentRadicalGL F S0 (Fin n) l :=
  adelicRadicalGL_mono fun a b e => by
    unfold m0; split_ifs with h1 h2 <;> try simp
    exact absurd (h.2 a b h1 (not_le.1 h2)) (not_lt.2 e)
theorem Cut.fil {l : Fin n → ℤ} {c} (h : Cut l c) {p : Sp n F} (hp : p ∈ GlobalIntertwining.RationalSiegelParabolic n F) (hr : p ∈ unipotentRadicalSp (wl l) F) :
    Fil (wl (m1 c)) (wl (m1 c)) p.val := by
  have r := mem_unipotentRadicalSp.1 hr
  have k : ∀ a b, m0 c a < m0 c b → l a < l b := fun a b e => by
    unfold m0 at e; split_ifs at e with h1 h2 h2 <;> try simp at e
    exact h.2 b a h2 (not_le.1 h1)
  rintro (a | a) (b | b) e <;> simp only [wl, m1, Sum.elim_inl, Sum.elim_inr] at e
  · have := k a b (by omega)
    rw [r _ _ (show wl l (.inl a) ≤ wl l (.inl b) from this.le), one_apply_ne]
    rintro ⟨⟩; omega
  · have := m0_bd c a; have := m0_bd c b; omega
  · obtain ⟨a', b', rfl⟩ := hp
    rw [siegelLevi_mul_siegelUnipotent_val]; simp
  · have := k b a (by omega)
    rw [r _ _ (show wl l (.inr a) ≤ wl l (.inr b) from neg_le_neg this.le), one_apply_ne]
    rintro ⟨⟩; omega
end EisensteinContinuation.L
