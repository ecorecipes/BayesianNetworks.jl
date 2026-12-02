using JET
using BayesianNetworks
using Test

@testset "JET static analysis" begin
    JET.test_package(BayesianNetworks; target_modules = (BayesianNetworks,), toplevel_logger = nothing)
end
