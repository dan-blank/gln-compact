import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.StablePart

namespace PadicSections.G.StableImageCommutation

open PadicSections.G.StableImageTrace Filter

theorem surj {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [IsArtinian R M]
    (T : M →ₗ[R] M) (x : M) (hx : x ∈ stab T) : ∃ z ∈ stab T, T z = x := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp T.eventually_iInf_range_pow_eq
  have h1 : stab T = LinearMap.range (T ^ n) := hn n le_rfl
  have h2 : stab T = LinearMap.range (T ^ (n + 1)) := hn (n + 1) (Nat.le_succ n)
  rw [h2] at hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(T ^ n) y, ?_, ?_⟩
  · rw [h1]; exact LinearMap.mem_range_self _ y
  · rw [pow_succ', Module.End.mul_apply]

theorem inj {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [IsArtinian R M]
    [IsNoetherian R M] (T : M →ₗ[R] M) (x : M) (hx : x ∈ stab T) (h0 : T x = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (T.eventually_iInf_range_pow_eq.and
    (Module.End.eventually_disjoint_ker_pow_range_pow T))
  obtain ⟨e1, e2⟩ := hn (n + 1) (Nat.le_succ n)
  have hr : x ∈ LinearMap.range (T ^ (n + 1)) := by
    have : x ∈ ⨅ m, LinearMap.range (T ^ m) := hx
    rwa [e1] at this
  have hk : x ∈ LinearMap.ker (T ^ (n + 1)) := by
    rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply, h0, map_zero]
  exact (Submodule.disjoint_def.mp e2) x hk hr

end PadicSections.G.StableImageCommutation
