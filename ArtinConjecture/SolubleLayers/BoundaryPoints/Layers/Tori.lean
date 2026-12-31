import ArtinConjecture.SolubleLayers.BoundaryPoints.Tori
import ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
import ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.RegularElements
import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.CriticalPoint
namespace ArtinSoluble.D.TorAux
open Lines Filter
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {S T Q : Set (Place p)} {l : L.G → ℤ_[p]}
  {w : Place p}

variable (c : IsConj L.K D.g₀)

theorem twist_apply (𝒯 : Torus Y L) (ξ g) : 𝒯.twist ξ g = L.half zq g * ξ (𝒯.π g) := MonoidHom.mul_apply _ _ _

theorem norm_twist (𝒯 : Torus Y L) (ξ) {η} (h : L.IsReal η) (g) : ‖((𝒯.twist ξ * η) g : Qp p) - 1‖ < 1 := by
  have mul : ∀ {x y : Qp p}, ‖x - 1‖ < 1 → ‖y - 1‖ < 1 → ‖x * y - 1‖ < 1 := fun {x y} a b => by
    rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, P.Log.norm_eq_one a, one_mul]) a)
  obtain ⟨n, hn⟩ := h.order
  rw [MonoidHom.mul_apply, twist_apply, Units.val_mul, Units.val_mul,
    show (L.half zq g : Qp p) = zq (D.sqrtEps (Subgroup.inclusion L.le g)).1 from rfl]
  refine mul (mul ?_ ?_) (P.Log.near_of_pow (k := n) (by rw [← Units.val_pow_eq_pow_val, hn]; simp))
  · rw [← map_one zq, ← map_sub, norm_padicIntEmbedding₅, ← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod]
    simp [D.sqrtEps_spec.2.1]
  have t : Tendsto (fun k : ℕ => p ^ k • (𝒯.π g).toAdd) atTop (nhds 0) := tendsto_pi_nhds.2 fun i => by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const
      ((𝒯.π g).toAdd i)
  have co : Continuous fun x : Fin 𝒯.k → ℤ_[p] => ‖(ξ (.ofAdd x) : Qp p) - 1‖ :=
    ((Units.continuous_val.comp (ξ.continuous.comp continuous_ofAdd)).sub continuous_const).norm
  obtain ⟨k, hk⟩ := (((co.tendsto' 0 0 (by simp)).comp t).eventually_lt_const one_pos).exists
  exact P.Log.near_of_pow (k := k) (by rwa [Function.comp, ofAdd_nsmul, map_pow] at hk)

end ArtinSoluble.D.TorAux
