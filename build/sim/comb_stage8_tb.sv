module comb_stage8_tb;
  logic clk = 0;
  logic rst;
  logic rst_t;
  logic [1-1:0] in_valid;
  logic [8-1:0] in_d;
  logic [1-1:0] out_valid;
  logic [8-1:0] out_d;
  logic [1-1:0] t_in_valid;
  logic [8-1:0] t_in_d;
  logic [1-1:0] t_e_out_valid;
  logic [8-1:0] t_e_out_d;
  leaneda_examples_comb_stage dut (.clk(clk), .rst(rst), .in_valid(in_valid), .in_d(in_d), .out_valid(out_valid), .out_d(out_d));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("comb_stage8.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; rst = 1; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h %h %h", rst_t, t_in_valid, t_in_d, t_e_out_valid, t_e_out_d);
      if (tb_code == 5) begin
    rst = rst_t;
    in_valid = t_in_valid;
    in_d = t_in_d;
      #1;
      tb_ok = (tb_k >= 1);
          if (tb_ok && out_valid !== t_e_out_valid) begin $display("MISMATCH out_valid k=%0d got=%h exp=%h", tb_k, out_valid, t_e_out_valid); tb_errs = tb_errs + 1; end
          if (tb_ok && out_d !== t_e_out_d) begin $display("MISMATCH out_d k=%0d got=%h exp=%h", tb_k, out_d, t_e_out_d); tb_errs = tb_errs + 1; end
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule
