import GaussianModel.SteinbergRankThree.Coordinates.Separation.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Laminations
import GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.Main
import GaussianModel.SteinbergRankThree.Coordinates.Values.Continuity
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Kronecker
import GaussianModel.SteinbergRankThree.Labels.Formulas.Main
import GaussianModel.SteinbergRankThree.Labels.Formulas.GenericFilter
import GaussianModel.SteinbergRankThree.Labels.Leaves.GenericRank

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] {P Q : Type} [Leaf P] [Leaf Q] {A B C : P → K.Sub Unit}

namespace Separate

def Agree (A B : P → K.Sub Unit) : Prop := Tendsto (fun z => dist (A z) (B z)) (generic P) (𝓝 0)

theorem agree_iff : Agree A B ↔ ∀ ε > 0, ∀ᶠ z in generic P, dist (A z) (B z) < ε := by simp [Agree, Metric.tendsto_nhds]

theorem Agree.symm (h : Agree A B) : Agree B A := by simpa only [Agree, dist_comm] using h

theorem Agree.trans (h : Agree A B) (k : Agree B C) : Agree A C :=
  squeeze_zero (fun _ => dist_nonneg) (fun z => dist_triangle _ (B z) _) (by simpa using Tendsto.add h k)

theorem isFn_shift (m) : IsFn ⊥ fun y : AffineLeaf => y.2 + site y.1.vec m :=
  isFn_pi fun j => ((isFn_apply j).comp isFn_snd).add (Hs.isFn_form isFn_fst (m j))

open Polynomial IntermediateField in
theorem exists_cubic : ∃ 𝕜 : Coef, (∃ z : Hs, 𝕜.Has z) ∧ ∀ z : Hs, 𝕜.Has z → ∀ ζ : Fin 3 → Cl, 𝕜.Has ζ → ∃ m, site z.vec m = ζ := by
  obtain ⟨θ, e⟩ := IsAlgClosed.exists_pow_nat_eq (ℓ : Cl) three_pos
  have i : IsIntegral ℚ_[ℓ] θ := Algebra.IsIntegral.isIntegral θ
  have := adjoin.finiteDimensional i
  have d : Module.finrank ℚ_[ℓ] ℚ_[ℓ]⟮θ⟯ = 3 := by
    rw [adjoin.finrank i, ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_three (a := (ℓ : ℚ_[ℓ])) fun b h => ?_)
      (by simp [e]) (monic_X_pow_sub_C _ three_ne_zero), natDegree_X_pow_sub_C]
    have := congrArg Padic.valuation h
    simp at this; omega
  let b := Module.finBasisOfFinrankEq _ _ d
  refine ⟨⟨ℚ_[ℓ]⟮θ⟯⟩, ⟨.of _ (b.linearIndependent.map' (val _).toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)),
    fun j => ((b 2)⁻¹ * b j.castSucc).2⟩, fun z h ζ k => ?_⟩
  have s : LinearMap.range z.form = ℚ_[ℓ]⟮θ⟯.toSubalgebra.toSubmodule :=
    have : FiniteDimensional ℚ_[ℓ] ℚ_[ℓ]⟮θ⟯.toSubalgebra.toSubmodule := this
    Submodule.eq_of_le_of_finrank_le (fun _ ⟨a, e⟩ => e ▸ (Hs.isFn_form isFn_id a).apply_mem h)
      (d.trans_le (by simp [LinearMap.finrank_range_of_inj z.form_injective]))
  choose m e using fun j => s.ge (k ⟨j, ()⟩)
  exact ⟨m, funext e⟩

variable [ValuedField K] [AdicField σ K]

theorem exists_pos (a : IsSlow A) (b : IsSlow B) (n : ¬Agree A B) : ∃ r > 0, Tendsto (fun z => dist (A z) (B z)) (generic P) (𝓝 r) := by
  obtain ⟨r, h⟩ := (a.sup b).exists_tendsto
  obtain ⟨s, k⟩ := (a.inf b).exists_tendsto
  have t := (h.sub k).congr fun _ => (dist_eq_rk ..).symm
  exact ⟨_, (ge_of_tendsto' t fun _ => dist_nonneg).lt_of_ne' fun e => n (by rwa [e] at t), t⟩

variable [IsRich K] {p : Pattern K}

theorem not_dense (b : p.Basic) (q : Pattern K) {J : Type} {f : J → Addr × M3 ℚ_[ℓ] × M3 ℚ_[ℓ]} (d : DenseRange f) :
    ¬∀ a z, ∀ δ > 0, ∀ ε > 0, ∃ y ∈ disc ((z, 0) : AffineLeaf) δ,
      dist ((p.pull 1 (f a).1).value y.1 (y.2 + site y.1.vec (f a).2.1)) (q.value y.1 (y.2 + site y.1.vec (f a).2.2)) < ε := fun h => by
  suffices k : ∀ u, Agree (fun t : Hs × (Fin 3 → Cl) × (Fin 3 → Cl) => (p.pull 1 u).value t.1 t.2.1) fun t => q.value t.1 t.2.2 by
    obtain ⟨ρ, ⟨z, m⟩, s, ε, e, b⟩ := b
    obtain ⟨t, m, l⟩ := ((frequently_mem_region (z := (z, 0, 0)) (ρ := ρ) (by simpa)).and_eventually
      (s.eventually_all.2 fun u _ => agree_iff.1 ((k u).trans (k 0).symm) ε e)).exists
    obtain ⟨u, i, g⟩ := b _ (mem_region_prod.1 m).1 t.2.1
    exact g.not_gt (by simpa using l u i)
  refine fun u => by_contra fun n => ?_
  obtain ⟨r, r0, t⟩ := exists_pos (Pattern.isSlow_value _ (𝕜 := ⊥) isFn_fst (isFn_fst.comp isFn_snd))
    (q.isSlow_value (𝕜 := ⊥) isFn_fst (isFn_snd.comp isFn_snd)) n
  obtain ⟨𝕜, ⟨z, has⟩, onto⟩ := exists_cubic
  obtain ⟨⟨z, ζ, ζ'⟩, -, has, s, s0, far⟩ := mem_generic.1 (t.eventually_const_lt (half_lt_self r0)) 𝕜 (z, 0, 0)
    (by rintro (i | i | i); exacts [has i, zero_mem _, zero_mem _]) 1 one_pos
  obtain ⟨m, rfl⟩ := onto z (has <| .inl ·) ζ (has <| .inr <| .inl ·)
  obtain ⟨m', rfl⟩ := onto z (has <| .inl ·) ζ' (has <| .inr <| .inr ·)
  have c m : ∀ᶠ x in 𝓝 m, site z.vec x ∈ disc (site z.vec m) s := eventually_all.2 fun j =>
    (((z.form.continuous_of_finiteDimensional.comp (continuous_apply j.1)).sub (continuous_const (y := z.form (m j.1)))).nnnorm.tendsto' m 0
      (by simp)).eventually_le_const s0
  have e := Metric.equicontinuousAt_iff_right.1 (p.equicontinuous_value (continuous_const (y := 1)) continuous_id continuous_zero continuous_zero u)
    (r / 4) (by positivity)
  obtain ⟨a, e, c, c'⟩ := d.mem_nhds (e.prod_nhds ((c m).prod_nhds (c m')))
  obtain ⟨δ, d, k⟩ := exists_mapsTo_disc (isFn_fst.prodMk ((isFn_shift (f a).2.1).prodMk (isFn_shift (f a).2.2))) (z, 0) s0
  obtain ⟨y, i, l⟩ := h a z δ d (r / 4) (by positivity)
  have far : r / 2 < _ := far (Jet.disc_le (by simp only [zero_add]; rintro (i | i | i); exacts [Jet.mem_disc (z := z) i, c i, c' i]) le_rfl (k y i))
  have e := e (y.1, y.2 + site y.1.vec (f a).2.1)
  simp only [Pi.zero_apply, Pattern.scale_zero, id] at e
  linarith [far.trans_le (dist_triangle _ ((p.pull 1 (f a).1).value y.1 (y.2 + site y.1.vec (f a).2.1)) _)]

end Separate

namespace Pattern.Basic
open Separate
variable [ValuedField K] [AdicField σ K] [IsRich K] {p : Pattern K} (b : p.Basic)
include b

theorem mem_range (q : Pattern K) {h : Addrˣ} (e : ∀ u, Agree ((p.pull 1 u).value · 0) ((q.pull h u).value · 0)) : h.1 ∈ Set.range addr := by
  by_contra n
  refine not_dense b (q.pull h 0) (denseRange_triple (h := -h) fun ⟨a, e⟩ => n ⟨-a, by simp [e]⟩) fun (a, a') z δ d ε e0 => ?_
  obtain ⟨y, m, l⟩ := ((frequently_mem_disc z d).and_eventually (agree_iff.1 (e (-(addr a' * h))) ε e0)).exists
  rw [← p.value_rename _ _ a, ← q.value_rename _ _ a'] at l
  exact ⟨(y, 0), by rintro (i | i); exacts [m i, Jet.mem_disc (z := (0 : Fin 3 → Cl)) i], by simpa [add_comm (addr a)] using l⟩

end SteinbergRankThree.Coordinates.Pattern.Basic
