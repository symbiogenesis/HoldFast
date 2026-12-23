// SPDX-License-Identifier: Apache-2.0
use std::{env, path::PathBuf, process::Command};

// This local crate accepts only the reviewed output of [the packet lowerer](../../../toolchain/first_slice.py).
const COMPONENT: &str = "41b3cf1fc6ff9fc92a363b0bc3ac661604fee0df951601cdd82fa74a7e00dd70";

fn main() {
    assert_eq!(env::var("TARGET").unwrap(), "aarch64-unknown-linux-gnu");
    assert_eq!(env::var("HOST").unwrap(), env::var("TARGET").unwrap());
    println!("cargo::rerun-if-changed=abi.c");
    println!("cargo::rerun-if-changed=packet.c");
    let digest = Command::new("/usr/bin/sha256sum").arg("packet.c").output().unwrap();
    assert!(digest.status.success());
    assert_eq!(digest.stdout, format!("{COMPONENT}  packet.c\n").as_bytes());

    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let object = out.join("packet.o");
    assert!(Command::new("/usr/bin/cc")
        .args(["-std=c11", "-ffreestanding", "-O2", "-Wall", "-Werror", "-Wno-unused-function",
               "-c", "abi.c", "-o"])
        .arg(&object).status().unwrap().success());
    assert!(Command::new("/usr/bin/ar").arg("rcsD")
        .arg(out.join("libholdfast_packet.a")).arg(&object).status().unwrap().success());
    println!("cargo::rustc-link-search=native={}", out.display());
    println!("cargo::rustc-link-lib=static=holdfast_packet");
}
