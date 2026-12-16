{ pkgs }:
let
  rocq = pkgs.rocqPackages_9_1;
  importer = rocq.mkRocqDerivation {
    pname = "lean-import";
    repo = "rocq-lean-import";
    version = "0.0.1";
    release."0.0.1" = {
      rev = "d8017d9b67051c0cd6a98c785e2abe08d801c042";
      hash = "sha256-k5Opo5LYPgzIixGGXjJwAtF47qOuKxBeeoxCULez1+I=";
    };
    mlPlugin = true;
    buildInputs = [ rocq.stdlib ];
  };
  checker = rocq.rocq-core.withPackages (ps: [ ps.stdlib importer ]);
  tools = [ checker pkgs.bash pkgs.coreutils pkgs.gnugrep pkgs.gawk pkgs.diffutils ];
  image = pkgs.dockerTools.buildLayeredImage {
    name = "formalized-papers-rocq";
    config = {
      Env = [ "PATH=${pkgs.lib.makeBinPath tools}" "HOME=/tmp" ];
      WorkingDir = "/tmp/test";
      Cmd = [ "rocq" "--version" ];
    };
  };
in
{ inherit checker image; }
