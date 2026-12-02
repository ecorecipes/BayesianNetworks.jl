using Aqua
using BayesianNetworks
using Test

@testset "Aqua" begin
    Aqua.test_all(BayesianNetworks)
end
