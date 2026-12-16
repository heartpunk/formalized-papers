{
  description = "Formalized papers in Lean 4";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/master";
    lean4-nix.url = "github:heartpunk/lean4-nix/b5ca27c743f3c437ca564392d78efb2fa3505fb0";
    lean4-nix.inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs = { self, lean4-nix, nixpkgs }:
    let
      systems = [
        "aarch64-darwin"
        "aarch64-linux"
        "x86_64-linux"
      ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f system);
      packagesFor = system: import nixpkgs {
        inherit system;
        overlays = [ (lean4-nix.readToolchainFile ./lean-toolchain) ];
      };
      linuxChecks = nixpkgs.lib.genAttrs [ "x86_64-linux" "aarch64-linux" ] (system:
        import ./checks { pkgs = packagesFor system; src = self; });
    in {
      packages = builtins.mapAttrs (_: c: c.packages) linuxChecks;
      checks = builtins.mapAttrs (_: c: c.checks) linuxChecks;

      devShells = forAllSystems (system:
        let pkgs = packagesFor system;
        in {
          default = pkgs.mkShell {
            packages = [
              pkgs.lean
              pkgs.git
              pkgs.jujutsu
            ];
          };
        });
    };
}
