import Vendor.Whole.Dec30.FreeString.Core

#print axioms RH.GravityLaw.FreeString.oneStep
#print axioms RH.GravityLaw.FreeString.nearRest
#print axioms RH.GravityLaw.FreeString.exists_couplings
#print axioms RH.GravityLaw.FreeString.finApprox_word
#print axioms RH.GravityLaw.FreeString.uniformTime
#print axioms RH.GravityLaw.FreeString.uniformField
#print axioms RH.GravityLaw.FreeString.clustering
#print axioms RH.GravityLaw.FreeString.speedOne
#print axioms RH.GravityLaw.FreeString.interacting
#print axioms RH.GravityLaw.FreeString.no_mass_gap
#print axioms RH.GravityLaw.FreeString.Tuned.tendsto_zero
#print axioms RH.GravityLaw.FreeString.coreAt
#print axioms RH.GravityLaw.FreeString.continuumCore
#print axioms RH.GravityLaw.FreeString.continuumExistence

-- the statements are the tree's own, word for word
example : ∀ {κ : Type*} (T : RH.GravityLaw.ManyPoints.WaveSystem κ), RH.GravityLaw.ManyPoints.ContinuumCore T := @RH.GravityLaw.FreeString.continuumCore
example : ∀ {κ : Type*} (T : RH.GravityLaw.ManyPoints.WaveSystem κ), RH.GravityLaw.ManyPoints.ContinuumExistence T := @RH.GravityLaw.FreeString.continuumExistence
