import GaussianModel.FormsAsCovers.SheafTests.TotalSpace.SpecialFibre
import GaussianModel.FormsAsCovers.Period.Shtukas

namespace FormsAsCovers.Tests.Box
open Grand Global NumberField Filter Space FormsAsCovers.Tests.Cusp Real Sheaves Hecke
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph band step)
open FormsAsCovers.Period (total total_lift)

variable {n N : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] (G : Good n N) {x : P → Pair n} {Z Z' : P → ℝ}

variable (Ω x Z Z') in
structure Over : Prop where
  div : Z ∈ (total P).Div
  div' : Z' ∈ (total P).Div
  nonneg : 0 ≤ Z
  nonneg' : 0 ≤ Z'
  eq : Z ∘ Subtype.val = G.Z Ω fun p => (x p).chain
  eq' : Z' ∘ Subtype.val = G.Z' Ω fun p => (x p).chain
  inside {p : P} : 0 < Z p → p ∈ Ω

namespace Over
variable {G} (o : Over Ω G x Z Z')
include o

variable [IsPrincipalIdealRing (𝓞 (Fld n))] (h : Places Ω (fun p => (x p).chain) fun p => graph (x p).det)
include h

variable [NeZero n] [FormsAsCovers.Graph.IsGauss (Fld n)] [Subsingleton (InfinitePlace (Fld n))] (dets : Graph.IsChains fun p => (x p).det)
  [NeZero N] (K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N) {σ : ℝ}
include dets

local notation "𝐒" => Good.S Ω (fun p => Pair.chain (x p)) G

end Over
end FormsAsCovers.Tests.Box
