import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.RamifiedPlaces
import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.UltrametricMatrices
import GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.MaximalSubfields
import GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.SkolemNoether

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open SteinbergForms (Base Cyclic F n ℓ Alg Mat reducedNorm₂ reducedCharpoly baseReducedCharpoly baseReducedNorm unitReducedNorm Ramified)
namespace Iso
variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Pl F)} (A : Away n S B)
open SteinbergForms.Definite.Orbits
open SteinbergForms.Away (proj projₐ adele)

lemma det_eq {γ : Mat F} {δ : B} (e : baseReducedCharpoly δ = γ.charpoly) : γ.det = baseReducedNorm δ := by rw [det_eq_sign_charpoly_coeff, ← e, Fintype.card_fin]; rfl

variable {A} {r : (Alg B (Ad F))ˣ →* AwayPartTimesOrders n S} (R : IsAwayPartOrdersMap A r)
include R

end Iso
open Iso SteinbergForms.Definite.Orbits

end GeneralLinearForms.JacquetLanglandsSteinberg
