import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply hasMap_diag)
variable [SteinbergRankThree.Datum] {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] (V : ValuedPow 𝒰 1 K) [v : IsScaled V]
  {k : I → ℕ} {S T : Set Site} {d d' d'' : ℕ} {e e' e'' x y c : I → Bop K}

variable (𝒰 k S d e) in
structure Blow where
  up (i) : K.Map (Fin (k i)) (Fin d)
  down (i) : K.Map (Fin d) (Fin (k i))
  countable : S.Countable
  isProj (i) : IsProj (e i)
  on_proj (i) : (e i).On S
  on_up (i) : On S (up i).graph
  on_down (i) : On S (down i).graph
  retract : ∀ᶠ i in 𝒰, Retract (rep _ (e i)) 1 (up i) (down i)

namespace Blow
variable (α : Blow 𝒰 k S d e) (β : Blow 𝒰 k S d' e') (γ : Blow 𝒰 k S d'' e'')

def magnusAuxiliaryRingMap (x : I → Bop K) : V.K.Map (Fin d) (Fin d') := Classical.epsilon (Tends V fun i => (β.up i).comp ((rep _ (x i)).comp (α.down i)))

end Blow
end SteinbergForms.Filling.Limit
