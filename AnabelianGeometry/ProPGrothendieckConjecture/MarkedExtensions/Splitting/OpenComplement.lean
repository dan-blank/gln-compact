import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
section
variable {G A : Type} [Group G] [CommGroup A] (b : G →* MulAut A) {T : Subgroup G}
def splCo (z : T → A) : Prop := ∀ x y, z (x * y) = z x * b x (z y)
variable {b}
theorem splCo.one {z : T → A} (h : splCo b z) : z 1 = 1 := by simpa using h 1 1
variable (b) {N : Type} [CommGroup N] [T.Normal] [TopologicalSpace G] (q : N →* A) (j : N →* T) (D : Subgroup G)
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F)
variable {P N : Type} [Group P] [TopologicalSpace P] [Pf P] [CommGroup N] [TopologicalSpace N] [Pf N] (j : N →ₜ* P) (t : P →ₜ* F)
theorem exists_pow_prime_pow_mem_nhds_one (h : IsProPGroup₃ p P) (x : P) {O : Set P} (hO : O ∈ nhds 1) : ∃ k, x ^ p ^ k ∈ O := by
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  obtain ⟨k, hk⟩ := isPGroup_quotient_of_Pp h V (QuotientGroup.mk' _ x)
  exact ⟨k, hV _ (by rw [map_one, map_pow, hk])⟩
theorem proP_of_extension_of_proP (hF : IsProPGroup₃ p F) (hN : IsProPGroup₃ p N) (hs : Function.Surjective t) (hk : ∀ y, t y = 1 ↔ ∃ x, j x = y) : IsProPGroup₃ p P := Pp_of_pow_prime_pow_mem_nhds fun x O hO => by
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  have ho : IsOpenMap t := MonoidHom.isOpenMap_of_sigmaCompact t.toMonoidHom hs t.continuous
  obtain ⟨k, v, hv, e⟩ := exists_pow_prime_pow_mem_nhds_one hF (t x) ((ho _ V.isOpen).mem_nhds ⟨1, V.toSubgroup.one_mem, map_one t⟩)
  obtain ⟨m, hm⟩ := (hk (x ^ p ^ k * v⁻¹)).1 (by rw [map_mul, map_inv, map_pow, e, mul_inv_cancel])
  obtain ⟨l, hl⟩ := exists_pow_prime_pow_mem_nhds_one hN m ((V.isOpen.preimage j.continuous).mem_nhds (by simp))
  refine ⟨k + l, hV _ ?_⟩
  have h1 : QuotientGroup.mk' V.toSubgroup v = 1 := (QuotientGroup.eq_one_iff _).2 hv
  have h2 : QuotientGroup.mk' V.toSubgroup (j (m ^ p ^ l)) = 1 := (QuotientGroup.eq_one_iff _).2 hl
  rw [map_pow, hm, map_pow, map_mul, map_inv, h1, inv_one, mul_one] at h2
  rw [map_one, pow_add, pow_mul, map_pow, h2]
end
end ProPGrothendieck.MarkedExtensions₂
