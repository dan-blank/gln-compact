import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
namespace ArtinSoluble.G.Can.KuriharaRescaling
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime]

def IsPow (H : Subgroup (𝔾 p)) (τ τ' : 𝔾 p) (a : ℤ_[p]) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∃ k ∈ H, (p : ℤ_[p]) ^ n ∣ a - m ∧ τ' = τ ^ m * k ^ p ^ n

theorem isPow_tame {w : Place p} (hw : w.IsMoving) {τ τ' : 𝔾 p} (h : τ ∈ w.I) (h' : τ' ∈ w.I) (one : w.tame τ = 1)
    (ε : ∀ x ∈ w.I, eps p x = 1) : IsPow w.I τ τ' (w.tame τ') := fun n => by
  have mul : ∀ x ∈ w.I, ∀ y, w.tame (x * y) = w.tame x + w.tame y := fun x hx y => by simp [w.tame_mul, ε x hx]
  have pow : ∀ x ∈ w.I, ∀ m : ℕ, w.tame (x ^ m) = m * w.tame x := fun x hx m => by
    induction m with
    | zero => simpa using mul 1 (one_mem _) 1
    | succ m ih => rw [pow_succ', mul x hx, ih]; push_cast; ring
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n (w.tame τ'))
  obtain ⟨k, hk, e⟩ : b ∈ w.tame '' w.I := PadicInt.denseRange_natCast.induction_on b
    (w.isClosed_I.isCompact.image w.continuous_tame).isClosed fun m => ⟨τ ^ m, pow_mem h m, by rw [pow τ h, one, mul_one]⟩
  refine ⟨_, k, hk, ⟨b, hb⟩, hw.tame_injOn h' (mul_mem (pow_mem h _) (pow_mem hk _)) ?_⟩
  rw [mul _ (pow_mem h _), pow τ h, pow k hk, one, e]; push_cast; linear_combination hb

end ArtinSoluble.G.Can.KuriharaRescaling
