import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Ultraproducts
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.GradedModule
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Fibre

noncomputable section
namespace FormsAsCovers.Tests.Tower
open Grand Grand.Variety Finset Sec Filter MulOpposite
open RamanujanBound (Koszul.d Koszul.d_d)
open QuaternionForms (Rk)
open GaussianFoundations.Laurent (OpField UltraPower)
variable {K P P' : Type} [OpField K] {d : ℕ} (T : Tower K d P)

variable (K) in
abbrev Coeff : Type := (UltraPower (Values K) late)ᵐᵒᵖ

abbrev AmbientModule₃ : Type := ModuleUltraproduct (Values K) fun n => (T.X n).Amb

instance : Module T.Ring T.AmbientModule₃ := inferInstance
instance : Module (Subring.center T.Ring) T.AmbientModule₃ := (Subring.center T.Ring).toSubsemiring.module
instance : SMul (Subring.center T.Ring) T.AmbientModule₃ := (inferInstance : Module (Subring.center T.Ring) T.AmbientModule₃).toSMul

def limΓ (Q : T.Deg) : Submodule (Coeff K) T.AmbientModule₃ := ModuleUltraproduct.lim fun n => (T.X n).Γ (Q n)

variable {T} {U V : P → ℝ} {L Q : T.Deg} {s : T.Ring} {v : T.AmbientModule₃}

theorem limΓ_le (u : T.Near U Q) (k : T.Near V L) (l : U ≤ V) : T.limΓ Q ≤ T.limΓ L := ModuleUltraproduct.lim_le (almost_Γ u k l)

theorem Maps.smul (h : T.Maps L s) (u : T.Near U Q) : v ∈ T.limΓ Q → s • v ∈ T.limΓ (L + Q) := by
  rintro ⟨x, m, rfl⟩; exact ModuleUltraproduct.lim_le (h u) ⟨s • x, fun n => ⟨_, m n, rfl⟩, rfl⟩

theorem Rk_limΓ (u : T.Near U Q) : Rk (T.limΓ Q) ⊥ = .ofReal (T.vol U) := by
  have t := (ENNReal.tendsto_ofReal (T.tendsto u)).congr fun n => ((T.X n).Rk_Γ _).symm
  obtain ⟨k, l⟩ := ENNReal.exists_nat_gt (ENNReal.ofReal_ne_top (r := T.vol U))
  rw [← ModuleUltraproduct.lim_bot]
  exact tendsto_nhds_unique (ModuleUltraproduct.tendsto_Rk (fun n => (T.X n).fg_Γ _) (t.eventually_le_const l)).2 t

theorem smul_scalar_mem {x : ∀ n, Cen (T.X n)} (h : ∀ n, (x n).1 ∈ (T.X n).𝒜 (L n)) {j : ℕ} (m : v ∈ T.limΓ (Q + j • L)) : scalar x • v ∈ T.limΓ (Q + (j + 1) • L) := by
  obtain ⟨y, m, rfl⟩ := m
  rw [succ_nsmul, ← add_assoc, add_comm]
  exact ⟨fun n => (x n).1 • y n, fun n => h n _ _ (m n), rfl⟩

theorem koszul_limΓ {x : ∀ n, Fin (d + 1) → Cen (T.X n)} (h : ∀ n, IsParams (T.X n) (L n) (x n)) (q : T.Near U Q) {c : Finset (Fin (d + 1)) → T.AmbientModule₃}
    (m : ∀ S, c S ∈ T.limΓ (Q + #S • L)) (z : Koszul.d (fun i => scalar (x · i)) c = 0) :
    ∃ b : _ → T.AmbientModule₃, (∀ S, b S ∈ T.limΓ (Q + #S • L)) ∧ Koszul.d (fun i => scalar (x · i)) b = c := by
  have ev (c : _ → ∀ n, (T.X n).Amb) S : Koszul.d (fun i => scalar (x · i)) (ModuleUltraproduct.mk (Values K) ∘ c) S = ModuleUltraproduct.mk _ fun n => Koszul.d (x n) (c · n) S := by
    simp only [RamanujanBound.Koszul.d_apply, ← Finset.sum_fn, map_sum]
    exact sum_congr rfl fun i _ => ((ModuleUltraproduct.mk (Values K)).map_zsmul _ fun n => (x n i).1 • c (S.erase i) n).symm
  choose y m e using m
  obtain rfl : ModuleUltraproduct.mk _ ∘ y = c := funext e
  obtain ⟨a, o, k⟩ := ModuleUltraproduct.exists_one_all (V := Values K) (x := fun S n => Koszul.d (x n) (y · n) S) (X := fun _ _ => ⊥) fun S => by rw [← ev, z]; exact zero_mem _
  choose b mb w using fun n => (h n).exact (T.polytope q n) 0 le_rfl (op (a n) • y · n) (fun S => Submodule.smul_mem _ _ (by rw [zero_add]; exact m S n))
    fun S => (map_koszul (DistribSMul.toAddMonoidHom (T.X n).Amb (op (a n))) (x := x n) (y := x n) (fun i v => (smul_comm (x n i).1 _ v).symm) (y · n) S).symm.trans (k n S)
  exact ⟨ModuleUltraproduct.mk _ ∘ fun S => (b · S), fun S => ⟨_, fun n => by simpa only [zero_add] using! mb n S, rfl⟩,
    funext fun S => (ev ..).trans (.trans (congrArg _ (funext fun n => (sub_eq_zero.1 (w n S)).symm)) (ModuleUltraproduct.mk_smul_one o))⟩

variable (T) in
def Γ (ι : P' → P) (D : P' → ℝ) : Submodule (Coeff K) T.AmbientModule₃ where
  carrier := {v | v = 0 ∨ ∃ U Q, T.Near U Q ∧ U ∘ ι ≤ D ∧ v ∈ T.limΓ Q}
  zero_mem' := .inl rfl
  add_mem' := by
    rintro v w (rfl | ⟨U, Q, h, l, m⟩) k
    · rwa [zero_add]
    obtain rfl | ⟨V, L, k, l', m'⟩ := k
    exacts [.inr ⟨U, Q, h, l, by rwa [add_zero]⟩,
      .inr ⟨_, _, T.sup h k, sup_le l l', add_mem (limΓ_le h (T.sup h k) le_sup_left m) (limΓ_le k (T.sup h k) le_sup_right m')⟩]
  smul_mem' c _ := Or.imp (by rintro rfl; exact smul_zero c) fun ⟨U, Q, h, l, m⟩ => ⟨U, Q, h, l, Submodule.smul_mem _ c m⟩

theorem le_Γ {ι : P' → P} {D} (u : T.Near U Q) (l : U ∘ ι ≤ D) : T.limΓ Q ≤ T.Γ ι D := fun _ m => .inr ⟨U, Q, u, l, m⟩

theorem smul_mem_Γ {ι : P' → P} {D D'} (l : U ∘ ι ≤ D) : s ∈ T.sec U → v ∈ T.Γ ι D' → s • v ∈ T.Γ ι (D + D') := by
  rintro (rfl | ⟨_, _, a, k, h⟩) (rfl | ⟨_, _, b, l', m⟩)
  exacts [.inl (smul_zero _), .inl (zero_smul ..), .inl (smul_zero _), le_Γ (T.add a b) (fun p => add_le_add ((k _).trans (l p)) (l' p)) (h.smul b m)]

theorem Γ_eq (u : T.Near U Q) : T.Γ id U = T.limΓ Q := le_antisymm (by rintro v (rfl | ⟨_, _, k, l, m⟩); exacts [zero_mem _, limΓ_le k u l m]) (le_Γ u le_rfl)

variable (T) in
def wholeMod [Algebra ℚ K] : T.whole.Mod (Coeff K) T.AmbientModule₃ where
  N := T.Γ id
  smul := smul_mem_Γ le_rfl
  exact := by
    rintro U V _ ⟨L, x, l, h, rfl⟩ ⟨Q, q⟩ c e m - z
    have k (j : ℕ) := Γ_eq (T.add q (near_nsmul l j))
    obtain ⟨b, m, e⟩ := koszul_limΓ h q (fun S => (k _).le (m S)) (z.trans (zero_smul ..))
    exact ⟨b, 0, fun S => (k _).ge (m S), fun _ => Submodule.zero_mem _, by rw [e, smul_zero, add_zero]⟩

namespace IsFibre
variable {S : Set P} {z : P → ℝ} {Z : T.Deg} {X : Subring.center T.Ring} (h : T.IsFibre S z Z X) {D : S → ℝ}

include h

theorem smul_mem (u : T.Near U Q) (m : v ∈ T.limΓ Q) : X • v ∈ T.limΓ (Z + Q) := (Maps.of_mem h.mem).smul u m

end IsFibre
end FormsAsCovers.Tests.Tower
