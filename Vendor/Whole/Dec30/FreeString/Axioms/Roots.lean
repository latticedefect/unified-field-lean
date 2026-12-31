import Vendor.Whole.Dec30.FreeString.Roots

#print axioms RH.GravityLaw.FreeString.exists_theory
#print axioms RH.GravityLaw.FreeString.circleExistence
#print axioms RH.GravityLaw.FreeString.continuum_core
#print axioms RH.GravityLaw.FreeString.rootIInputs_iff
#print axioms RH.GravityLaw.FreeString.rootIInputs_iff_area
#print axioms RH.GravityLaw.FreeString.rootII_iff
#print axioms RH.GravityLaw.FreeString.rootIIRen_iff
#print axioms RH.GravityLaw.FreeString.rootIIRen_of_gowdyCore

example : ∀ {κ : Type*} (T : RH.GravityLaw.ManyPoints.WaveSystem κ), RH.GravityLaw.Root.CircleExistence T := @RH.GravityLaw.FreeString.circleExistence
