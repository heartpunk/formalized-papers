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
    in {
      devShells = forAllSystems (system:
        let
          pkgs = import nixpkgs {
            inherit system;
            overlays = [ (lean4-nix.readToolchainFile ./lean-toolchain) ];
          };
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
