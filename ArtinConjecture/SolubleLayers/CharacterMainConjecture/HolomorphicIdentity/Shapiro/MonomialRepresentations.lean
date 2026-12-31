import Mathlib
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
variable {k G Γ U M ν : Type} [Field k] [Group G] [Group Γ] [AddCommGroup U] [Module k U] [AddCommGroup M] [Module k M] [Fintype ν]

def Acts (H : Subgroup Γ) (ρ : Γ → Module.End k U) : Prop := ∀ a ∈ H, ∀ b ∈ H, ∀ u, ρ (a * b) u = ρ a (ρ b u)
def Coc (H : Subgroup Γ) (ρ : Γ → Module.End k U) (c : Γ → U) : Prop := ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + ρ a (c b)

section
variable {H N : Subgroup Γ} {ρ : Γ → Module.End k U} {c : Γ → U}

theorem cores (fin : N.relIndex H ≠ 0) (A : Acts H ρ) (z : Coc H ρ c) (m : U) (e : ∀ g ∈ N, c g = ρ g m - m) :
    ∃ (Q : Type) (_ : Fintype Q) (r : Q → Γ) (o : Q), (∀ q, r q ∈ H) ∧ (∀ q, r q ∈ N ↔ o = q) ∧
      ∀ g ∈ H, (Fintype.card Q : k) • c g = ρ g (∑ q, (ρ (r q) m - c (r q))) - ∑ q, (ρ (r q) m - c (r q)) := by
  have := Subgroup.fintypeOfIndexNeZero fin
  refine ⟨H ⧸ N.subgroupOf H, this, fun q => q.out, (1 : H), fun q => q.out.2, fun q => ?_, fun g hg => ?_⟩
  · conv_rhs => rw [← q.out_eq', QuotientGroup.eq]
    simp [Subgroup.mem_subgroupOf]
  lift g to H using hg
  nth_rw 2 [← (MulAction.bijective g).sum_comp]
  rw [map_sum, ← Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]
  refine (Finset.sum_eq_card_nsmul fun q _ => ?_).symm
  obtain ⟨u, h⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H) (g • q.out)
  rw [MulAction.Quotient.mk_smul_out] at h
  have x := H.mul_mem g.2 q.out.2
  simp [h, A _ x _ u.1.2, z _ x _ u.1.2, e u.1.1 u.2, A _ g.2 _ q.out.2, z _ g.2 _ q.out.2]; abel

theorem trace (fin : N.relIndex H ≠ 0) (A : Acts H ρ) (m : U) (e : ∀ g ∈ N, ρ g m = m) :
    ∃ y, (∀ g ∈ H, ρ g y = y) ∧ (∀ W : Submodule k U, (∀ g ∈ H, ρ g m ∈ W) → y ∈ W) ∧
      ∀ P : U →ₗ[k] M, (∀ g ∈ H, g ∉ N → P (ρ g m) = 0) → P y = P m := by
  obtain ⟨Q, _, r, o, a, b, h⟩ := cores (c := 0) fin A (by simp [Coc]) m fun g h => by simp [e g h]
  simp only [Pi.zero_apply, sub_zero, smul_zero] at h
  refine ⟨_, fun g m => sub_eq_zero.1 (h g m).symm, fun W w => W.sum_mem fun q _ => w _ (a q), fun P z => ?_⟩
  rw [map_sum, Fintype.sum_eq_single o fun q n => z _ (a q) (mt (b q).1 n.symm), e _ ((b o).2 rfl)]

structure Summand (H N : Subgroup Γ) (ρ : Γ → Module.End k U) (χ : Γ → k) (π : U →ₗ[k] k) (v : U) : Prop where
  le : N ≤ H
  fin : N.relIndex H ≠ 0
  acts : Acts H ρ
  proj : ∀ g ∈ N, ∀ u, π (ρ g u) = χ g * π u
  incl : ∀ g ∈ N, ρ g v = χ g • v
  one : π v = 1
  off : ∀ g ∈ H, g ∉ N → π (ρ g v) = 0

end

structure Ind (L K : Subgroup G) (ρ : G → Module.End k U) (ψ : G → k) (π : U →ₗ[k] k) (v : U) (t : ν → G) : Prop
    extends Summand L K ρ ψ π v where
  id : ∀ u, ρ 1 u = u
  mem : ∀ j, t j ∈ L
  inj : ∀ i j, t i * (t j)⁻¹ ∈ K → i = j
  ext : ∀ u u', (∀ j, π (ρ (t j) u) = π (ρ (t j) u')) → u = u'

namespace Ind
variable {L K : Subgroup G} {ρ : G → Module.End k U} {ψ : G → k} {π : U →ₗ[k] k} {v : U} {t : ν → G} (I : Ind L K ρ ψ π v t)
  {h : G → U} {l g : G}
include I

theorem coord (a : ν → k) (i) : π (ρ (t i) (∑ j, a j • ρ (t j)⁻¹ v)) = a i := by
  simp only [map_sum, map_smul, ← I.acts _ (I.mem _) _ (inv_mem (I.mem _))]
  rw [Fintype.sum_eq_single i fun j n => by rw [I.off _ (mul_mem (I.mem i) (inv_mem (I.mem j))) (mt (I.inj i j) n.symm), smul_zero]]
  simp [I.id, I.one]

theorem sum (u : U) : ∑ j, π (ρ (t j) u) • ρ (t j)⁻¹ v = u := I.ext _ _ (I.coord _)

end Ind
end ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
