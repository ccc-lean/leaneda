module leaneda_examples_shiftreg2 (
    input  var logic         clk,
    input  var logic         rst,
    input  var logic [8-1:0] d  ,
    output var logic [8-1:0] out
);
    logic [8-1:0] r0;
    logic [8-1:0] r1;

    always_comb begin
        out = r1;
    end
    always_ff @ (posedge clk) begin
        if (rst) begin
            r0 <= 8'd0;
        end else begin
            r0 <= d;
        end
    end

    always_ff @ (posedge clk) begin
        if (rst) begin
            r1 <= 8'd0;
        end else begin
            r1 <= r0;
        end
    end
endmodule
//# sourceMappingURL=shiftreg2.sv.map
